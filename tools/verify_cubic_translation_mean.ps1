$ErrorActionPreference = 'Stop'
$proofRoot = (Resolve-Path (Join-Path $PSScriptRoot '../lean')).Path
$buildId = [guid]::NewGuid().ToString('N')
$isolated = [IO.Path]::GetFullPath((Join-Path $proofRoot "../tmp/cubic-average-lean-$buildId"))
New-Item -ItemType Directory -Force -Path $isolated | Out-Null
$defaultLocal = [IO.Path]::GetFullPath((Join-Path $proofRoot '.lake/build/lib/lean'))
$packageDirs = $env:LEAN_PATH -split [IO.Path]::PathSeparator | Where-Object {
    $_ -and ([IO.Path]::GetFullPath($_) -ne $defaultLocal)
}
$env:LEAN_PATH = (@($isolated) + @($packageDirs)) -join [IO.Path]::PathSeparator

$seen = @{}
$order = [Collections.Generic.List[string]]::new()
function Add-ProofModule([string]$module) {
    if ($seen.ContainsKey($module)) { return }
    $seen[$module] = $true
    $source = Join-Path $proofRoot "$module.lean"
    foreach ($line in [IO.File]::ReadLines($source)) {
        if ($line -match '^import (GoldbachAverage\w+)\s*$') { Add-ProofModule $Matches[1] }
    }
    $order.Add($module)
}
Add-ProofModule GoldbachAverageTheorem
Add-ProofModule GoldbachAverageLiteralShift

& lean --version
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
foreach ($module in $order) {
    $source = Join-Path $proofRoot "$module.lean"
    $output = & lean -o (Join-Path $isolated "$module.olean") $source 2>&1
    $status = $LASTEXITCODE
    $output | Write-Output
    if ($status -ne 0) { exit $status }
    $declarations = switch ($module) {
        'GoldbachAverageTheorem' { 'GoldbachAverageTheorem.cubicTranslationMean' }
        'GoldbachAverageLiteralShift' {
            'GoldbachAverageLiteralShift.count_eq_orderedCount_shiftedSupport'
            'GoldbachAverageLiteralShift.mean_eq_orderedCount_shiftedSupport'
        }
    }
    foreach ($decl in $declarations) {
        $name = [regex]::Escape($decl)
        $audit = [regex]::Match(($output -join "`n"), "'$name' depends on axioms:\s*\[([^\]]*)\]")
        if (-not $audit.Success) { throw "Missing axiom audit for $decl" }
        $allowed = @('propext', 'Classical.choice', 'Quot.sound')
        $unexpected = $audit.Groups[1].Value.Split(',').Trim() | Where-Object { $_ -notin $allowed }
        if ($unexpected) { throw "Unexpected axioms for ${decl}: $($unexpected -join ', ')" }
    }
}
Write-Output "$($order.Count) project modules rebuilt into $isolated"

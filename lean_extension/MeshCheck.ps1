# Check all integer price inequalities in small blocks with the Lean kernel.
# Only the built-in Lean library is needed for this part.
[CmdletBinding()]
param(
    [Parameter(Mandatory=$true)][string]$Build,
    [string]$Compiler = 'lean',
    [ValidateRange(1,8)][int]$Jobs = 3
)
$ErrorActionPreference = 'Stop'
$Build = (New-Item -ItemType Directory -Force -Path $Build).FullName
$BlockPath = (New-Item -ItemType Directory -Force -Path (Join-Path $Build 'Mesh')).FullName
$sourceRoot = $PSScriptRoot
$originalPath = $env:LEAN_PATH
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
function Test-PriceModule {
    param([string]$Name)
    $logFile = Join-Path $Build "$Name.log"
    $inputFile = Join-Path $sourceRoot "$Name.lean"
    $outputFile = Join-Path $Build "$Name.olean"
    Write-Output "Checking $Name"
    & $Compiler -j 1 "--root=$sourceRoot" -o $outputFile $inputFile *> $logFile
    $status = $LASTEXITCODE
    Get-Content -LiteralPath $logFile
    if ($status -ne 0) { throw "Lean reported an error in $Name" }
}
try {
    $env:TEMP = $Build
    $env:TMP = $Build
    $env:LEAN_PATH = $Build
    foreach ($module in 'MeshCore','MeshBook','MeshBands') {
        Test-PriceModule $module
    }
    0..63 | ForEach-Object -ThrottleLimit $Jobs -Parallel {
        $ErrorActionPreference = 'Stop'
        $Name = 'Block{0:D2}' -f $_
        $logFile = Join-Path $using:BlockPath "$Name.log"
        $inputFile = Join-Path $using:sourceRoot "Mesh/$Name.lean"
        $outputFile = Join-Path $using:BlockPath "$Name.olean"
        Write-Output "Checking Mesh.$Name"
        $timer = [Diagnostics.Stopwatch]::StartNew()
        & $using:Compiler -j 1 "--root=$using:sourceRoot" -o $outputFile $inputFile *> $logFile
        $status = $LASTEXITCODE
        Get-Content -LiteralPath $logFile
        if ($status -ne 0) { throw "Lean reported an error in Mesh.$Name" }
        Write-Output ("Verified Mesh.{0} in {1:F1} s" -f $Name,$timer.Elapsed.TotalSeconds)
    }
    Test-PriceModule 'MeshAll'
}
finally {
    $env:LEAN_PATH = $originalPath
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
}

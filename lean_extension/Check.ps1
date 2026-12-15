# Run with PowerShell 7 and the existing Lean 4.36.0 installation.
# Compiled project inputs and package libraries are read-only.
[CmdletBinding()]
param(
    [Parameter(Mandatory=$true)][string]$Build,
    [string]$Project = (Join-Path $PSScriptRoot '../lean_analytic'),
    [string]$Library,
    [string]$Compiler = 'lean',
    [ValidateRange(1,16)][int]$Threads = 2,
    [string]$MeshLibrary,
    [ValidateRange(1,8)][int]$MeshJobs = 4,
    [ValidateSet('All','Analysis','Final')][string]$Stage = 'All'
)
$ErrorActionPreference = 'Stop'
$Project = (Resolve-Path -LiteralPath $Project).Path
if (-not $Library) { $Library = Join-Path $Project '.lake/build/lib/lean' }
$Library = (Resolve-Path -LiteralPath $Library).Path
foreach ($inputModule in 'UpperIsolate','MarginalRank','SmoothnessDecrease','OddSpectrum','IncrementRate','ImplicitFormula','WeightedRadius','RadiusEnclosures',
    'OmittedForm','SymmetricRaw','ShortFiberDual','WeightedGround','MarginalDual','TopLevelBridges',
    'PowerControl','AsymptoticsAndIncrementLower','HighDimensionalGap','RefinedLimit','SectorCross','RowCopy',
    'FiberAndRadiusBounds','EigenLocalization','SecondEigen','LineScaling',
    'RowPair','MarginalAngle','CountLevels','LightLog','CellPenalty','RelativeUpper') {
    $inputFile = Join-Path $Library "MaynardTaoAnalytic/$inputModule.olean"
    if (-not (Test-Path -LiteralPath $inputFile -PathType Leaf)) {
        throw "Compiled project input missing at $inputFile. Supply -Library with the compiled root."
    }
}
$packages = Join-Path $Project '.lake/packages'
$libs = @(Get-ChildItem -LiteralPath $packages -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
})
$Build = (New-Item -ItemType Directory -Force -Path $Build).FullName
$originalPath = $env:LEAN_PATH
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
Push-Location -LiteralPath $Project
try {
    $env:TEMP = $Build
    $env:TMP = $Build
    # The mesh can also be compiled separately while the analysis is running.
    # Analysis uses just the three small input modules and stops before MeshResult.
    # Final uses the output of both earlier stages. The default builds everything.
    if (-not $MeshLibrary) {
        $MeshLibrary = Join-Path $Build 'integer-table'
        if ($Stage -eq 'All') {
            & (Join-Path $PSScriptRoot 'MeshCheck.ps1') -Build $MeshLibrary -Compiler $Compiler -Jobs $MeshJobs
            if ($LASTEXITCODE -ne 0) { throw 'The integer table did not compile.' }
        }
    }
    $MeshLibrary = (Resolve-Path -LiteralPath $MeshLibrary).Path
    $inputs = @('MeshCore','MeshBook','MeshBands')
    if ($Stage -ne 'Analysis') { $inputs += 'MeshAll' }
    foreach ($module in $inputs) {
        if (-not (Test-Path -LiteralPath (Join-Path $MeshLibrary "$module.olean") -PathType Leaf)) {
            throw "Missing $module in $MeshLibrary. Build the table with MeshCheck.ps1."
        }
    }
    $env:LEAN_PATH = (@($MeshLibrary, $Build, $Library) + $libs) -join [IO.Path]::PathSeparator
    & $Compiler --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean could not be started.' }
    $analysis = @('Vertex','Trace','Adjacent','Window','WindowRate','AllLevels','RankKernel','Tilt','Spike','Channel','ChargeSymmetry','ChargeForm','Charge',
        'FinitePower','Slabs','BandControl','BandLift','Centered','KernelGeometry','PinnedKernel','DiagonalKernel','WaveDiag','WaveError','WaveCross','WaveSum','WaveSpace','FiniteDefect','FiniteSpectrum',
        'MarkedKernel','MarkedRows','MarkedTest','MarkedBound','MarkedLimit','MarkedExact','MarkedInterval','MarkedQuotient',
        'WeightedCore','WeightedPower','WeightedBand','WeightedPin','WeightedSpace','WeightedResidual','WeightedCross','WeightedSum','WeightedDefect','WeightedSpectrum','WeightedAll',
        'BridgeDual','BridgeShrink','BridgeWord','BridgeDilation','BridgeRow','BridgeScore','BridgeFinite','BridgeScale','BridgeThreshold','BridgeSpectrum',
        'VaryStep','VaryCurve','VaryEnergy','VaryInterval','VaryGap',
        'SignedForm','SignedRow','SignedJump','SignedBudget','SignedIntegral','SignedAxis','SignedPosition','SignedScale','SignedDilation','SignedTest','SignedCritical',
        'BetaMoment','BetaLower',
        'BetaWeight','BetaReciprocal','BetaArrival',
        'PeriodBounds','PeriodShift',
        'PriceFiber','PriceData','PriceKernel','PriceBound','PriceSimplex','PriceLimit',
        'LadderSym','LadderSoft','LadderBand','LadderPick','LadderFade','LadderCost',
        'LadderPack','LadderLayout','LadderCells','LadderDivide','LadderSectors','LadderParts',
        'LadderMoment','LadderCauchy','LadderCellCost','LadderCollapse',
        'LadderFill','LadderFillTest','LadderProduct','LadderFillMass','LadderFillRow','LadderDressed',
        'LadderSeed','LadderNorm','LadderPrice','LadderReturn','LadderPressure',
        'LadderUpper','LadderScale','LadderArithmetic','LadderWitness','LadderTail','LadderLimit',
        'RootKernel','RootSmall','RootRow','RootLinear','RootWeight','RootVariation','RootCharge','RootSquare',
        'RootFiber','RootBalance','RootProfile','RootNear','RootLimit','RootNumeric',
        'KyGram','KyPair','KyTrace','KyCap','KyLimit','KyInactive',
        'KyWindow','KyCost','KyAssemble','KyScale','KyWeights','KyDiagonal',
        'KyWave','KyPlane','KySpike','KyResidue','KyZoom','KyFocus',
        'KySection','KyContract','KyVector','KySmallGram','KyFubini',
        'KyEnergy','KyBox','KyProject','KyJacobian','KyChange','KyJacBound','KyKernel',
        'KyGrid','KyReplace','KyBounds','KySeed','KyPositions','KySeedLaw',
        'KyBalance','KyDiagonalForm','KyTwin','KySlice','KyNormalized','KyMixed',
        'KyMismatch','KyTests','KyGap',
        'LapMoment','LapCut','LapLog','LapNorm','LapValue','LapSector','LapMark','LapBuckets',
        'LapBasis','LapMass','LapInsert','LapEdge','LapPencil','LapPair',
        'LapSign','LapBound','LapTotals','LapRaw','LapSquare','LapLimit',
        'LapPolys','LapTaylor','LapRound','LapRoot','LapInteger','LapNode','LapConvolution',
        'LapTest','LapData','LapCertified',
        'FineCost','FineBill','FineProfile','FineWindow','FineContract','FineLimit',
        'LiftPair','LiftRate','LiftSat','LiftRow','LiftInsert','LiftReturn',
        'LiftError','DualScore','LiftValue','ShortDual','ShortRow','ShortLog',
        'ShortPoint','ShortBound','TailWeight','TailRows','JoinScores','DualThreshold',
        'SharpLower','SharpUpper',
        'MeshLine','MeshShift','MeshSlope','MeshData','MeshGuard','MeshContinuous',
        'MeshMotion','MeshTail','MeshWide','MeshFar','MeshRaw','MeshRawCheck',
        'MeshConcave','MeshTranslate','MeshIntegral','MeshSuffix','MeshRectangle','MeshNodes',
        'MeshReal','MeshCertified','MeshLogData','MeshTangent','MeshHat','MeshReproduce',
        'MeshTents','MeshGeometry','MeshTiles','MeshTileCheck','MeshChord','MeshAxes',
        'MeshPrimitive','MeshParcels','MeshPay','MeshRule','MeshPack','MeshRows',
        'MeshFee')
    $final = @('MeshResult','Audit')
    $modules = switch ($Stage) {
        'Analysis' { $analysis }
        'Final'    { $final }
        'All'      { $analysis + $final }
    }
    foreach ($name in $modules) {
        Write-Output "Checking $name"
        $inputFile = Join-Path $PSScriptRoot "$name.lean"
        $outputFile = Join-Path $Build "$name.olean"
        $logFile = Join-Path $Build "$name.log"
        & $Compiler -j $Threads "--root=$PSScriptRoot" -o $outputFile $inputFile *> $logFile
        $status = $LASTEXITCODE
        Get-Content -LiteralPath $logFile
        if ($status -ne 0) { throw "Lean reported an error in $name" }
    }
}
finally {
    Pop-Location
    $env:LEAN_PATH = $originalPath
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
}

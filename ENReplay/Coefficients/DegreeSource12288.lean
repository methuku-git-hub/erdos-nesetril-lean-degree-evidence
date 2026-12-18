module
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part001
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part002
meta import ENReplay.KernelRfl
public import ENReplay.RunCollect
meta import ENReplay.ReplayLiteral
public import EN.Certificate.ReplayStagedMerge
public import ENReplay.Batches.Degree.B0192
public import ENReplay.Batches.Degree.B0196
public import ENReplay.Batches.Degree.B0200
public import ENReplay.Batches.Degree.B0204
public import ENReplay.Batches.Degree.B0208
public import ENReplay.Batches.Degree.B0212

@[expose] public section

/- ENReplay.Coefficients.DegreeSource12288 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12288

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12288.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12288
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12304

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12304.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12304
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12320

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12320.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12320
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12336

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12336.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12336
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12352

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12352.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12352
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12368

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12368.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12368
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12384

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12384.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12384
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12400

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12400.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12400
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12416

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12416.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12416
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12432

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12432.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12432
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12448

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12448.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12448
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12464

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12464.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12464
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12480

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12480.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12480
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12496

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12496.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12496
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12512

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12512.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12512
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12528

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12528.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12528
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12544

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12544.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12544
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12560

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12560.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12560
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12576

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12576.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12576
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12592

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12592.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12592
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12608

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12608.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12608
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12624

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12624.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12624
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12640

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12640.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12640
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12656

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12656.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12656
end
end

/- ENReplay.Coefficients.DegreeSource12672 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12672

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12672.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12672
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12688

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12688.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12688
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12704

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12704.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12704
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12720

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12720.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12720
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12736

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12736.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12736
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12752

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12752.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12752
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12768

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12768.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12768
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12784

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12784.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12784
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12800

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12800.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12800
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12816

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12816.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12816
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12832

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12832.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12832
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12848

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12848.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12848
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12864

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12864.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12864
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12880

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12880.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12880
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12896

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12896.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12896
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12912

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12912.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12912
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12928

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12928.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12928
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12944

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12944.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12944
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12960

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12960.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12960
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12976

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12976.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12976
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12992

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12992.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12992
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13008

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13008.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13008
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13024

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13024.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13024
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13040

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13040.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13040
end
end

/- ENReplay.Coefficients.DegreeSource13056 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13056

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13056.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13056
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13072

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13072.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13072
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13088

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13088.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13088
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13104

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13104.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13104
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13120

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13120.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13120
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13136

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13136.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13136
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13152

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13152.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13152
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13168

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13168.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13168
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13184

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13184.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13184
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13200

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13200.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13200
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13216

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13216.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13216
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13232

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13232.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13232
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13248

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13248.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13248
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13264

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13264.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13264
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13280

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13280.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13280
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13296

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13296.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13296
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13312

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13312.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13312
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13328

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13328.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13328
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13344

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13344.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13344
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13360

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13360.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13360
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13376

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13376.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13376
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13392

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13392.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13392
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13408

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13408.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13408
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13424

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13424.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13424
end
end

/- ENReplay.Coefficients.DegreeSource13440 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13440

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13440.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13440
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13456

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13456.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13456
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13472

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13472.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13472
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13488

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13488.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13488
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13504

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13504.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13504
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13520

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13520.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13520
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13536

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13536.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13536
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13552

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13552.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13552
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13568

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13568.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13568
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13584

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13584.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13584
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13600

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13600.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13600
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13616

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13616.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13616
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13632

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13632.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13632
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13648

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13648.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13648
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13664

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13664.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13664
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13680

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13680.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13680
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13696

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13696.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13696
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13712

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13712.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13712
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13728

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13728.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13728
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13744

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13744.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13744
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13760

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13760.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13760
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13776

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13776.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13776
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13792

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13792.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13792
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource13808

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows13808.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource13808
end
end

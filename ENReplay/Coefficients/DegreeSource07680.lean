module
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part001
meta import ENReplay.KernelRfl
public import ENReplay.RunCollect
meta import ENReplay.ReplayLiteral
public import EN.Certificate.ReplayStagedMerge
public import ENReplay.Batches.Degree.B0120
public import ENReplay.Batches.Degree.B0124
public import ENReplay.Batches.Degree.B0128
public import ENReplay.Batches.Degree.B0132
public import ENReplay.Batches.Degree.B0136
public import ENReplay.Batches.Degree.B0140

@[expose] public section

/- ENReplay.Coefficients.DegreeSource07680 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07680

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07680.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07680
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07696

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07696.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07696
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07712

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07712.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07712
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07728

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07728.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07728
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07744

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07744.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07744
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07760

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07760.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07760
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07776

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07776.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07776
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07792

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07792.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07792
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07808

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07808.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07808
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07824

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07824.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07824
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07840

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07840.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07840
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07856

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07856.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07856
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07872

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07872.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07872
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07888

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07888.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07888
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07904

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07904.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07904
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07920

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07920.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07920
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07936

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07936.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07936
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07952

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07952.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07952
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07968

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07968.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07968
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07984

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07984.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07984
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08000

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08000.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08000
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08016

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08016.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08016
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08032

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08032.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08032
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08048

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08048.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08048
end
end

/- ENReplay.Coefficients.DegreeSource08064 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08064

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08064.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08064
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08080

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08080.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08080
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08096

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08096.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08096
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08112

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08112.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08112
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08128

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08128.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08128
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08144

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08144.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08144
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08160

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08160.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08160
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08176

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08176.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08176
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08192

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08192.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08192
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08208

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08208.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08208
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08224

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08224.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08224
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08240

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08240.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08240
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08256

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08256.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08256
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08272

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08272.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08272
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08288

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08288.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08288
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08304

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08304.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08304
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08320

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08320.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08320
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08336

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08336.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08336
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08352

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08352.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08352
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08368

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08368.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08368
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08384

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08384.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08384
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08400

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08400.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08400
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08416

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08416.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08416
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08432

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08432.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08432
end
end

/- ENReplay.Coefficients.DegreeSource08448 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08448

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08448.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08448
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08464

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08464.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08464
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08480

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08480.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08480
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08496

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08496.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08496
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08512

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08512.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08512
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08528

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08528.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08528
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08544

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08544.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08544
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08560

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08560.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08560
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08576

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08576.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08576
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08592

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08592.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08592
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08608

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08608.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08608
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08624

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08624.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08624
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08640

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08640.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08640
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08656

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08656.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08656
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08672

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08672.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08672
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08688

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08688.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08688
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08704

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08704.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08704
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08720

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08720.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08720
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08736

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08736.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08736
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08752

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08752.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08752
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08768

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08768.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08768
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08784

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08784.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08784
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08800

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08800.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08800
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08816

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08816.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08816
end
end

/- ENReplay.Coefficients.DegreeSource08832 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08832

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08832.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08832
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08848

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08848.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08848
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08864

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08864.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08864
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08880

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08880.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08880
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08896

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08896.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08896
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08912

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08912.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08912
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08928

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08928.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08928
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08944

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08944.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08944
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08960

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08960.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08960
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08976

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08976.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08976
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource08992

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows08992.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource08992
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09008

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09008.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09008
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09024

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09024.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09024
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09040

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09040.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09040
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09056

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09056.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09056
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09072

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09072.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09072
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09088

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09088.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09088
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09104

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09104.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09104
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09120

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09120.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09120
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09136

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09136.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09136
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09152

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09152.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09152
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09168

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09168.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09168
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09184

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09184.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09184
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource09200

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows09200.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource09200
end
end

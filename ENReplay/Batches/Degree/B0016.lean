module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3031253) 67108864, degreeTerms% "02436 1;02437 -1;06175 -1;07336 -1;12341 -1;12450 -1;09624 -1;10070 -1;12836 -1;13151 -1;09673 -1;10145 -1;12887 -2;13246 -2;14497 -1;14558 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02437 P003.1105;06175 P003.1106;07336 P003.1078;09624 P003.1092;10070 P003.1079;12341 P003.1100;12450 P003.1080;12836 P003.1093;13151 P003.1081;09673 P003.1104;10145 P003.1086;12887 P003.1096;13246 P003.1087;12887 P003.1102;13246 P003.1088;14497 P003.1097;14558 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2070677) 67108864, degreeTerms% "02449 1;02457 -1;04863 -1;07308 -2;07331 -2;10077 -4;12456 -1;13158 -2;12476 -1;13240 -2;14563 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02457 P003.1073;04863 P003.1074;07308 P003.1075;07331 P003.1076;10077 P003.1077;07331 P003.1078;10077 P003.1079;12456 P003.1080;13158 P003.1081;07308 P003.1082;12476 P003.1083;10077 P003.1107;13240 P003.1085;10077 P003.1108;13240 P003.1087;13158 P003.1088;14563 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (177045) 8388608, degreeTerms% "02449 1;02450 -1;06094 -1;07308 -1;09631 -2;10077 -2;12843 -1;13158 -1;12378 -1;12476 -1;12881 -2;13240 -2;14502 -1;14563 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02450 P003.1109;06094 P003.1090;07308 P003.1075;09631 P003.1091;10077 P003.1077;09631 P003.1092;10077 P003.1079;12843 P003.1093;13158 P003.1081;12378 P003.1094;12476 P003.1083;12881 P003.1095;13240 P003.1085;12881 P003.1096;13240 P003.1087;14502 P003.1097;14563 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3338655) 67108864, degreeTerms% "02449 1;02452 -1;06169 -1;07331 -1;09631 -2;10077 -2;12348 -1;12456 -1;12843 -2;13158 -2;12881 -1;13240 -1;14502 -1;14563 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02452 P003.1098;06169 P003.1099;07331 P003.1076;09631 P003.1091;10077 P003.1077;12348 P003.1100;12456 P003.1080;12843 P003.1093;13158 P003.1081;09631 P003.1110;10077 P003.1107;12881 P003.1095;13240 P003.1085;12843 P003.1102;13158 P003.1088;14502 P003.1097;14563 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3338655) 67108864, degreeTerms% "02449 1;02452 -1;06169 -1;07331 -1;09631 -2;10077 -2;12348 -1;12456 -1;12843 -2;13158 -2;12881 -1;13240 -1;14502 -1;14563 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02452 P003.1098;06169 P003.1099;07331 P003.1076;09631 P003.1091;10077 P003.1077;12348 P003.1100;12456 P003.1080;12843 P003.1093;13158 P003.1081;09631 P003.1110;10077 P003.1107;12881 P003.1095;13240 P003.1085;12843 P003.1102;13158 P003.1088;14502 P003.1097;14563 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02449 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (177045) 8388608, degreeTerms% "02449 1;02450 -1;06094 -1;07308 -1;12378 -1;12476 -1;09631 -2;10077 -2;12881 -2;13240 -2;12843 -1;13158 -1;14502 -1;14563 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02450 P003.1109;06094 P003.1090;07308 P003.1075;09631 P003.1091;10077 P003.1077;09631 P003.1092;10077 P003.1079;12843 P003.1093;13158 P003.1081;12378 P003.1094;12476 P003.1083;12881 P003.1095;13240 P003.1085;12881 P003.1096;13240 P003.1087;14502 P003.1097;14563 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-526451) 8388608, degreeTerms% "02461 1;02472 -1;04874 -1;07314 -1;07350 -2;10091 -2;12460 -1;13170 -1;07367 -1;12486 -1;10171 -2;13281 -2;13300 -1;14581 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02472 P003.1073;04874 P003.1074;07314 P003.1075;07350 P003.1076;10091 P003.1077;07350 P003.1078;10091 P003.1079;12460 P003.1080;13170 P003.1081;07367 P003.1082;12486 P003.1083;10171 P003.1084;13281 P003.1085;10171 P003.1086;13281 P003.1087;13300 P003.1088;14581 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-189783) 16777216, degreeTerms% "02461 1;02468 -1;06075 -1;07314 -1;09645 -2;10091 -2;12855 -1;13170 -1;12389 -1;12486 -1;12922 -2;13281 -2;14520 -1;14581 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02468 P003.1073;06075 P003.1090;07314 P003.1075;09645 P003.1091;10091 P003.1077;09645 P003.1092;10091 P003.1079;12855 P003.1093;13170 P003.1081;12389 P003.1094;12486 P003.1083;12922 P003.1095;13281 P003.1085;12922 P003.1096;13281 P003.1087;14520 P003.1097;14581 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-754837) 67108864, degreeTerms% "02461 1;02464 -1;06182 -1;07350 -1;09645 -1;10091 -1;12353 -1;12460 -1;12855 -1;13170 -1;09699 -1;10171 -1;12922 -1;13281 -1;12941 -1;13300 -1;14520 -1;14581 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02464 P003.1098;06182 P003.1099;07350 P003.1076;09645 P003.1091;10091 P003.1077;12353 P003.1100;12460 P003.1080;12855 P003.1093;13170 P003.1081;09699 P003.1101;10171 P003.1084;12922 P003.1095;13281 P003.1085;12941 P003.1102;13300 P003.1088;14520 P003.1097;14581 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-754837) 67108864, degreeTerms% "02461 1;02464 -1;06182 -1;07350 -1;09645 -1;10091 -1;12353 -1;12460 -1;12855 -1;13170 -1;09699 -1;10171 -1;12922 -1;13281 -1;12941 -1;13300 -1;14520 -1;14581 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02464 P003.1098;06182 P003.1099;07350 P003.1076;09645 P003.1091;10091 P003.1077;12353 P003.1100;12460 P003.1080;12855 P003.1093;13170 P003.1081;09699 P003.1101;10171 P003.1084;12922 P003.1095;13281 P003.1085;12941 P003.1102;13300 P003.1088;14520 P003.1097;14581 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02461 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1720493) 33554432, degreeTerms% "02461 1;02462 -1;06125 -1;07367 -1;12389 -1;12486 -1;09699 -2;10171 -2;12922 -2;13281 -2;12941 -1;13300 -1;14520 -1;14581 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02462 P003.1073;06125 P003.1103;07367 P003.1082;12389 P003.1094;12486 P003.1083;09699 P003.1101;10171 P003.1084;12922 P003.1095;13281 P003.1085;09699 P003.1104;10171 P003.1086;12922 P003.1096;13281 P003.1087;12941 P003.1102;13300 P003.1088;14520 P003.1097;14581 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3142585) 33554432, degreeTerms% "02477 1;02488 -1;04880 -1;07320 -1;07343 -2;10105 -2;12465 -1;13183 -1;07379 -1;12481 -1;10157 -2;13260 -2;13313 -1;14587 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02488 P003.1073;04880 P003.1074;07320 P003.1075;07343 P003.1076;10105 P003.1077;07343 P003.1078;10105 P003.1079;12465 P003.1080;13183 P003.1081;07379 P003.1082;12481 P003.1083;10157 P003.1084;13260 P003.1085;10157 P003.1086;13260 P003.1087;13313 P003.1088;14587 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-596003) 67108864, degreeTerms% "02477 1;02484 -1;06100 -1;07320 -1;09659 -2;10105 -2;12868 -1;13183 -1;12383 -1;12481 -1;12901 -2;13260 -2;14526 -1;14587 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02484 P003.1073;06100 P003.1090;07320 P003.1075;09659 P003.1091;10105 P003.1077;09659 P003.1092;10105 P003.1079;12868 P003.1093;13183 P003.1081;12383 P003.1094;12481 P003.1083;12901 P003.1095;13260 P003.1085;12901 P003.1096;13260 P003.1087;14526 P003.1097;14587 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4536337) 67108864, degreeTerms% "02477 1;02480 -1;06118 -1;07343 -1;09659 -1;10105 -1;12359 -1;12465 -1;12868 -1;13183 -1;09685 -1;10157 -1;12901 -1;13260 -1;12954 -1;13313 -1;14526 -1;14587 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02480 P003.1098;06118 P003.1099;07343 P003.1076;09659 P003.1091;10105 P003.1077;12359 P003.1100;12465 P003.1080;12868 P003.1093;13183 P003.1081;09685 P003.1101;10157 P003.1084;12901 P003.1095;13260 P003.1085;12954 P003.1102;13313 P003.1088;14526 P003.1097;14587 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4536337) 67108864, degreeTerms% "02477 1;02480 -1;06118 -1;07343 -1;09659 -1;10105 -1;12359 -1;12465 -1;12868 -1;13183 -1;09685 -1;10157 -1;12901 -1;13260 -1;12954 -1;13313 -1;14526 -1;14587 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02480 P003.1098;06118 P003.1099;07343 P003.1076;09659 P003.1091;10105 P003.1077;12359 P003.1100;12465 P003.1080;12868 P003.1093;13183 P003.1081;09685 P003.1101;10157 P003.1084;12901 P003.1095;13260 P003.1085;12954 P003.1102;13313 P003.1088;14526 P003.1097;14587 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02477 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5777373) 67108864, degreeTerms% "02477 1;02478 -1;06195 -1;07379 -1;12383 -1;12481 -1;09685 -2;10157 -2;12901 -2;13260 -2;12954 -1;13313 -1;14526 -1;14587 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02478 P003.1073;06195 P003.1103;07379 P003.1082;12383 P003.1094;12481 P003.1083;09685 P003.1101;10157 P003.1084;12901 P003.1095;13260 P003.1085;09685 P003.1104;10157 P003.1086;12901 P003.1096;13260 P003.1087;12954 P003.1102;13313 P003.1088;14526 P003.1097;14587 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-828035) 16777216, degreeTerms% "02493 1;02501 -1;04895 -1;07385 -2;07402 -2;10204 -4;12497 -1;13344 -2;12506 -1;13383 -2;14593 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02501 P003.1073;04895 P003.1074;07385 P003.1075;07402 P003.1076;10204 P003.1077;07402 P003.1078;10204 P003.1079;12497 P003.1080;13344 P003.1081;07385 P003.1082;12506 P003.1083;10204 P003.1107;13383 P003.1085;10204 P003.1108;13383 P003.1087;13344 P003.1088;14593 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2298813) 67108864, degreeTerms% "02493 1;02494 -1;06106 -1;07385 -1;09732 -2;10204 -2;12985 -1;13344 -1;12423 -1;12506 -1;13024 -2;13383 -2;14532 -1;14593 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02494 P003.1109;06106 P003.1090;07385 P003.1075;09732 P003.1091;10204 P003.1077;09732 P003.1092;10204 P003.1079;12985 P003.1093;13344 P003.1081;12423 P003.1094;12506 P003.1083;13024 P003.1095;13383 P003.1085;13024 P003.1096;13383 P003.1087;14532 P003.1097;14593 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (132235) 33554432, degreeTerms% "02493 1;02496 -1;06201 -1;07402 -1;09732 -2;10204 -2;12407 -1;12497 -1;12985 -2;13344 -2;13024 -1;13383 -1;14532 -1;14593 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02496 P003.1098;06201 P003.1099;07402 P003.1076;09732 P003.1091;10204 P003.1077;12407 P003.1100;12497 P003.1080;12985 P003.1093;13344 P003.1081;09732 P003.1110;10204 P003.1107;13024 P003.1095;13383 P003.1085;12985 P003.1102;13344 P003.1088;14532 P003.1097;14593 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (132235) 33554432, degreeTerms% "02493 1;02496 -1;06201 -1;07402 -1;09732 -2;10204 -2;12407 -1;12497 -1;12985 -2;13344 -2;13024 -1;13383 -1;14532 -1;14593 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02496 P003.1098;06201 P003.1099;07402 P003.1076;09732 P003.1091;10204 P003.1077;12407 P003.1100;12497 P003.1080;12985 P003.1093;13344 P003.1081;09732 P003.1110;10204 P003.1107;13024 P003.1095;13383 P003.1085;12985 P003.1102;13344 P003.1088;14532 P003.1097;14593 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02493 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2298813) 67108864, degreeTerms% "02493 1;02494 -1;06106 -1;07385 -1;12423 -1;12506 -1;09732 -2;10204 -2;13024 -2;13383 -2;12985 -1;13344 -1;14532 -1;14593 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02494 P003.1109;06106 P003.1090;07385 P003.1075;09732 P003.1091;10204 P003.1077;09732 P003.1092;10204 P003.1079;12985 P003.1093;13344 P003.1081;12423 P003.1094;12506 P003.1083;13024 P003.1095;13383 P003.1085;13024 P003.1096;13383 P003.1087;14532 P003.1097;14593 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1457159) 16777216, degreeTerms% "02505 1;02510 -1;04900 -1;07396 -4;10211 -4;12501 -2;13357 -4;14597 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02510 P003.1073;04900 P003.1074;07396 P003.1075;07396 P003.1076;10211 P003.1077;07396 P003.1078;10211 P003.1079;12501 P003.1080;13357 P003.1081;07396 P003.1082;12501 P003.1083;10211 P003.1084;13357 P003.1085;10211 P003.1086;13357 P003.1087;13357 P003.1088;14597 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1327991) 33554432, degreeTerms% "02505 1;02506 -1;06131 -1;07396 -1;09739 -2;10211 -2;12998 -3;13357 -3;12412 -1;12501 -1;14536 -1;14597 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02506 P003.1109;06131 P003.1090;07396 P003.1075;09739 P003.1091;10211 P003.1077;09739 P003.1092;10211 P003.1079;12998 P003.1093;13357 P003.1081;12412 P003.1094;12501 P003.1083;12998 P003.1095;13357 P003.1085;12998 P003.1096;13357 P003.1087;14536 P003.1097;14597 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1327991) 33554432, degreeTerms% "02505 1;02506 -1;06131 -1;07396 -1;09739 -2;10211 -2;12412 -1;12501 -1;12998 -3;13357 -3;14536 -1;14597 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02506 P003.1109;06131 P003.1090;07396 P003.1075;09739 P003.1091;10211 P003.1077;09739 P003.1092;10211 P003.1079;12998 P003.1093;13357 P003.1081;12412 P003.1094;12501 P003.1083;12998 P003.1095;13357 P003.1085;12998 P003.1096;13357 P003.1087;14536 P003.1097;14597 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1327991) 33554432, degreeTerms% "02505 1;02506 -1;06131 -1;07396 -1;09739 -2;10211 -2;12412 -1;12501 -1;12998 -3;13357 -3;14536 -1;14597 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02506 P003.1109;06131 P003.1090;07396 P003.1075;09739 P003.1091;10211 P003.1077;09739 P003.1092;10211 P003.1079;12998 P003.1093;13357 P003.1081;12412 P003.1094;12501 P003.1083;12998 P003.1095;13357 P003.1085;12998 P003.1096;13357 P003.1087;14536 P003.1097;14597 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02505 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1327991) 33554432, degreeTerms% "02505 1;02506 -1;06131 -1;07396 -1;12412 -1;12501 -1;09739 -2;10211 -2;12998 -3;13357 -3;14536 -1;14597 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02506 P003.1109;06131 P003.1090;07396 P003.1075;09739 P003.1091;10211 P003.1077;09739 P003.1092;10211 P003.1079;12998 P003.1093;13357 P003.1081;12412 P003.1094;12501 P003.1083;12998 P003.1095;13357 P003.1085;12998 P003.1096;13357 P003.1087;14536 P003.1097;14597 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1445573) 33554432, degreeTerms% "02513 1;02516 -1;05409 -1;07564 -1;07594 -1;10307 -1;09508 -1;10354 -1;12746 -2;13519 -2;09534 -1;12796 -1;10399 -1;13566 -1;13618 -1;14634 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02516 P003.1111;05409 P003.1112;07564 P003.1113;07594 P003.1114;10307 P003.1115;09508 P003.1116;10354 P003.1117;12746 P003.1118;13519 P003.1119;09534 P003.1120;12796 P003.1121;10399 P003.1122;13566 P003.1123;12746 P003.1124;13519 P003.1125;13618 P003.1126;14634 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3648914119411488989586830346047917033) 24288266630011289939358529204009304064, degreeTerms% "02513 1;02521 -1;05466 -1;07564 -2;09600 -2;10307 -2;10354 -1;12796 -2;13519 -2;12818 -1;13566 -2;14634 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02521 P003.1128;05466 P003.1129;07564 P003.1113;09600 P003.1130;10307 P003.1115;07564 P003.1131;10354 P003.1117;12796 P003.1132;13519 P003.1119;09600 P003.1133;12796 P003.1121;12818 P003.1134;13566 P003.1123;10307 P003.1135;13519 P003.1125;13566 P003.1136;14634 P003.1127"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (961453503700860627768308471056027847) 24288266630011289939358529204009304064, degreeTerms% "02513 1;02514 -1;05478 -1;07594 -1;09600 -1;10307 -1;09534 -1;12746 -1;12796 -1;13519 -1;07623 -1;10399 -2;12818 -1;13566 -2;13618 -1;14634 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02514 P003.1111;05478 P003.1137;07594 P003.1114;09600 P003.1130;10307 P003.1115;09534 P003.1138;12746 P003.1118;12796 P003.1132;13519 P003.1119;07623 P003.1139;10399 P003.1122;12818 P003.1134;13566 P003.1123;10399 P003.1140;13618 P003.1126;13566 P003.1136;14634 P003.1127"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1445573) 33554432, degreeTerms% "02513 1;02516 -1;05409 -1;09508 -1;07564 -1;10354 -1;09534 -1;12746 -2;12796 -1;13519 -2;07594 -1;10307 -1;10399 -1;13618 -1;13566 -1;14634 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02516 P003.1111;05409 P003.1112;07564 P003.1113;07594 P003.1114;10307 P003.1115;09508 P003.1116;10354 P003.1117;12746 P003.1118;13519 P003.1119;09534 P003.1120;12796 P003.1121;10399 P003.1122;13566 P003.1123;12746 P003.1124;13519 P003.1125;13618 P003.1126;14634 P003.1127"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02513 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2656509) 67108864, degreeTerms% "02513 1;02514 -1;05478 -1;09534 -1;09600 -1;12796 -1;07623 -1;10399 -2;12818 -1;13566 -2;07594 -1;12746 -1;10307 -1;13519 -1;13618 -1;14634 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02514 P003.1111;05478 P003.1137;07594 P003.1114;09600 P003.1130;10307 P003.1115;09534 P003.1138;12746 P003.1118;12796 P003.1132;13519 P003.1119;07623 P003.1139;10399 P003.1122;12818 P003.1134;13566 P003.1123;10399 P003.1140;13618 P003.1126;13566 P003.1136;14634 P003.1127"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1455626008760744795639127928430845853) 6928187166872959493434445777785061376, degreeTerms% "02526 1;02535 -1;05416 -1;07570 -2;10314 -1;09513 -2;10366 -2;12759 -2;13526 -2;12780 -1;13559 -2;14639 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02535 P003.1128;05416 P003.1112;07570 P003.1113;07570 P003.1114;10314 P003.1115;09513 P003.1116;10366 P003.1117;12759 P003.1118;13526 P003.1119;09513 P003.1120;12759 P003.1121;10366 P003.1122;13526 P003.1123;12780 P003.1124;13559 P003.1125;13559 P003.1141;14639 P003.1127"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3346779) 33554432, degreeTerms% "02526 1;02530 -1;05471 -1;07570 -1;09607 -1;10314 -1;07588 -1;10366 -1;12806 -2;13526 -2;09567 -1;12759 -1;10347 -1;13559 -1;13573 -1;14639 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02530 P003.1142;05471 P003.1129;07570 P003.1113;09607 P003.1130;10314 P003.1115;07588 P003.1131;10366 P003.1117;12806 P003.1132;13526 P003.1119;09567 P003.1143;12759 P003.1121;12806 P003.1144;13526 P003.1123;10347 P003.1135;13559 P003.1125;13573 P003.1136;14639 P003.1127"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3346779) 33554432, degreeTerms% "02526 1;02530 -1;05471 -1;07570 -1;09607 -1;10314 -1;09567 -1;12759 -1;12806 -2;13526 -2;07588 -1;10366 -1;10347 -1;13559 -1;13573 -1;14639 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02530 P003.1142;05471 P003.1129;07570 P003.1113;09607 P003.1130;10314 P003.1115;07588 P003.1131;10366 P003.1117;12806 P003.1132;13526 P003.1119;09567 P003.1143;12759 P003.1121;12806 P003.1144;13526 P003.1123;10347 P003.1135;13559 P003.1125;13573 P003.1136;14639 P003.1127"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-13319147072889654220321469078566925) 866023395859119936679305722223132672, degreeTerms% "02526 1;02527 -1;05442 -1;09513 -1;07588 -1;10366 -1;09567 -1;12759 -1;12806 -1;13526 -1;07607 -1;12780 -1;10347 -2;13559 -2;13573 -1;14639 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02527 P003.1142;05442 P003.1145;09513 P003.1116;07588 P003.1131;10366 P003.1117;09567 P003.1138;12759 P003.1118;12806 P003.1132;13526 P003.1119;07607 P003.1146;12780 P003.1124;10347 P003.1135;13559 P003.1125;10347 P003.1147;13559 P003.1141;13573 P003.1136;14639 P003.1127"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02526 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1032115) 67108864, degreeTerms% "02526 1;02527 -1;05442 -1;09513 -1;09567 -1;12759 -1;07588 -1;10366 -1;12806 -1;13526 -1;07607 -1;12780 -1;10347 -2;13559 -2;13573 -1;14639 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02527 P003.1142;05442 P003.1145;09513 P003.1116;07588 P003.1131;10366 P003.1117;09567 P003.1138;12759 P003.1118;12806 P003.1132;13526 P003.1119;07607 P003.1146;12780 P003.1124;10347 P003.1135;13559 P003.1125;10347 P003.1147;13559 P003.1141;13573 P003.1136;14639 P003.1127"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1339239372762452200573451582729) 20282409603651670423947251286016, degreeTerms% "02539 1;02546 -1;05428 -1;07577 -1;07581 -1;10319 -2;09527 -1;12766 -1;13533 -1;09560 -1;12802 -1;10333 -1;13538 -2;12773 -1;13592 -1;14644 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02546 P003.1148;05428 P003.1112;07577 P003.1113;07581 P003.1149;10319 P003.1115;09527 P003.1116;10319 P003.1117;12766 P003.1118;13533 P003.1119;09560 P003.1120;12802 P003.1121;10333 P003.1122;13538 P003.1150;12773 P003.1124;13538 P003.1125;13592 P003.1126;14644 P003.1127"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1107793) 16777216, degreeTerms% "02539 1;02546 -1;05428 -1;07577 -1;09527 -1;10319 -2;07581 -1;12766 -1;13533 -1;09560 -1;12802 -1;12773 -1;13538 -2;10333 -1;13592 -1;14644 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02546 P003.1148;05428 P003.1112;07577 P003.1113;07581 P003.1149;10319 P003.1115;09527 P003.1116;10319 P003.1117;12766 P003.1118;13533 P003.1119;09560 P003.1120;12802 P003.1121;10333 P003.1122;13538 P003.1150;12773 P003.1124;13538 P003.1125;13592 P003.1126;14644 P003.1127"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (19361) 4194304, degreeTerms% "02539 1;02542 -1;05435 -1;07581 -1;09527 -1;10319 -1;09548 -1;12766 -2;13533 -1;07616 -1;10333 -1;12773 -1;13538 -1;10406 -1;13592 -2;14644 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02542 P003.1148;05435 P003.1137;07581 P003.1149;09527 P003.1130;10319 P003.1115;09548 P003.1151;12766 P003.1118;12766 P003.1152;13533 P003.1119;07616 P003.1139;10333 P003.1122;12773 P003.1134;13538 P003.1150;10406 P003.1147;13592 P003.1126;13592 P003.1136;14644 P003.1127"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (19361) 4194304, degreeTerms% "02539 1;02542 -1;05435 -1;09527 -1;07581 -1;10319 -1;09548 -1;12766 -2;13533 -1;07616 -1;12773 -1;10333 -1;13538 -1;10406 -1;13592 -2;14644 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02542 P003.1148;05435 P003.1137;07581 P003.1149;09527 P003.1130;10319 P003.1115;09548 P003.1151;12766 P003.1118;12766 P003.1152;13533 P003.1119;07616 P003.1139;10333 P003.1122;12773 P003.1134;13538 P003.1150;10406 P003.1147;13592 P003.1126;13592 P003.1136;14644 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02539 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (388307167008012314990028444358859) 3833375415090165710126030493057024, degreeTerms% "02539 1;02540 -1;05485 -1;09560 -2;12802 -1;07616 -2;10333 -2;12773 -2;13538 -2;10406 -1;13592 -2;14644 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02540 P003.1128;05485 P003.1153;09560 P003.1120;09560 P003.1133;12802 P003.1121;07616 P003.1139;10333 P003.1122;12773 P003.1134;13538 P003.1150;07616 P003.1146;12773 P003.1124;10333 P003.1135;13538 P003.1125;10406 P003.1147;13592 P003.1126;13592 P003.1136;14644 P003.1127"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-994897) 67108864, degreeTerms% "02552 1;02559 -1;05490 -1;07627 -1;07711 -1;10411 -2;09612 -1;12830 -1;13623 -1;09855 -1;13030 -1;11115 -1;13826 -2;13458 -1;14720 -1;15045 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02559 P000.0035;05490 P000.0025;07627 P000.0026;07711 P000.0027;10411 P000.0028;09612 P003.1154;10411 P000.0004;12830 P000.0006;13623 P000.0008;09855 P000.0018;13030 P000.0020;11115 P000.0022;13826 P000.0024;13458 P000.0045;13826 P000.0012;14720 P000.0014;15045 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-994897) 67108864, degreeTerms% "02552 1;02559 -1;05490 -1;07627 -1;09612 -1;10411 -2;07711 -1;12830 -1;13623 -1;09855 -1;13030 -1;13458 -1;13826 -2;11115 -1;14720 -1;15045 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02559 P000.0035;05490 P000.0025;07627 P000.0026;07711 P000.0027;10411 P000.0028;09612 P003.1154;10411 P000.0004;12830 P000.0006;13623 P000.0008;09855 P000.0018;13030 P000.0020;11115 P000.0022;13826 P000.0024;13458 P000.0045;13826 P000.0012;14720 P000.0014;15045 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-463609) 16777216, degreeTerms% "02552 1;02555 -1;06333 -1;07711 -1;09612 -1;10411 -1;12516 -1;12830 -2;13623 -1;10373 -1;11115 -1;13458 -1;13826 -1;14649 -1;14720 -2;15045 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02555 P000.0035;06333 P000.0032;07711 P000.0027;09612 P000.0030;10411 P000.0028;12516 P000.0005;12830 P000.0006;12830 P000.0007;13623 P000.0008;10373 P000.0021;11115 P000.0022;13458 P000.0023;13826 P000.0024;14649 P003.1155;14720 P000.0014;14720 P000.0015;15045 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-463609) 16777216, degreeTerms% "02552 1;02555 -1;06333 -1;09612 -1;07711 -1;10411 -1;12516 -1;12830 -2;13623 -1;10373 -1;13458 -1;11115 -1;13826 -1;14649 -1;14720 -2;15045 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02555 P000.0035;06333 P000.0032;07711 P000.0027;09612 P000.0030;10411 P000.0028;12516 P000.0005;12830 P000.0006;12830 P000.0007;13623 P000.0008;10373 P000.0021;11115 P000.0022;13458 P000.0023;13826 P000.0024;14649 P003.1155;14720 P000.0014;14720 P000.0015;15045 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02552 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1685919) 67108864, degreeTerms% "02552 1;02553 -1;08296 -1;09855 -2;13030 -1;10373 -2;11115 -2;13458 -2;13826 -2;14649 -1;14720 -2;15045 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02553 P000.0000;08296 P000.0017;09855 P000.0018;09855 P000.0019;13030 P000.0020;10373 P000.0021;11115 P000.0022;13458 P000.0023;13826 P000.0024;10373 P000.0009;13458 P000.0045;11115 P000.0011;13826 P000.0012;14649 P003.1155;14720 P000.0014;14720 P000.0015;15045 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (433505) 33554432, degreeTerms% "02565 1;02580 -1;05497 -1;07631 -1;07723 -1;10425 -1;09619 -1;10439 -1;12836 -1;13635 -1;09862 -1;13041 -1;11128 -1;13846 -1;13479 -1;13853 -1;14734 -1;15050 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02580 P000.0000;05497 P000.0025;07631 P000.0026;07723 P000.0027;10425 P000.0028;09619 P003.1154;10439 P000.0004;12836 P000.0006;13635 P000.0008;09862 P000.0018;13041 P000.0020;11128 P000.0022;13846 P000.0024;13479 P000.0045;13853 P000.0012;14734 P000.0014;15050 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-276479) 33554432, degreeTerms% "02565 1;02575 -1;05518 -1;07631 -1;09638 -1;10425 -1;07730 -1;10439 -1;12849 -1;13635 -1;09890 -1;13041 -1;13472 -1;13846 -1;11135 -1;13853 -1;14759 -1;15050 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02575 P000.0000;05518 P000.0029;07631 P000.0026;09638 P000.0030;10425 P000.0028;07730 P000.0003;10439 P000.0004;12849 P000.0007;13635 P000.0008;09890 P000.0019;13041 P000.0020;13472 P000.0023;13846 P000.0024;11135 P000.0011;13853 P000.0012;14759 P000.0015;15050 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (96863) 2097152, degreeTerms% "02565 1;02571 -1;06347 -1;07723 -1;09638 -1;10425 -1;12521 -1;12836 -1;12849 -1;13635 -1;10380 -1;11128 -1;13472 -1;13846 -1;14659 -1;14734 -1;14759 -1;15050 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02571 P000.0000;06347 P000.0032;07723 P000.0027;09638 P000.0030;10425 P000.0028;12521 P000.0005;12836 P000.0006;12849 P000.0007;13635 P000.0008;10380 P000.0021;11128 P000.0022;13472 P000.0023;13846 P000.0024;14659 P003.1155;14734 P000.0014;14759 P000.0015;15050 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1354857) 67108864, degreeTerms% "02565 1;02568 -1;06228 -1;09619 -1;07730 -1;10439 -1;12521 -1;12836 -1;12849 -1;13635 -1;10293 -1;13479 -1;11135 -1;13853 -1;14659 -1;14734 -1;14759 -1;15050 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02568 P000.0000;06228 P000.0001;09619 P003.1154;07730 P000.0003;10439 P000.0004;12521 P000.0005;12836 P000.0006;12849 P000.0007;13635 P000.0008;10293 P000.0009;13479 P000.0045;11135 P000.0011;13853 P000.0012;14659 P003.1155;14734 P000.0014;14759 P000.0015;15050 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02565 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1857919) 33554432, degreeTerms% "02565 1;02566 -1;08301 -1;09862 -1;09890 -1;13041 -1;10380 -1;11128 -1;13472 -1;13846 -1;10293 -1;13479 -1;11135 -1;13853 -1;14659 -1;14734 -1;14759 -1;15050 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02566 P000.0000;08301 P000.0017;09862 P000.0018;09890 P000.0019;13041 P000.0020;10380 P000.0021;11128 P000.0022;13472 P000.0023;13846 P000.0024;10293 P000.0009;13479 P000.0045;11135 P000.0011;13853 P000.0012;14659 P003.1155;14734 P000.0014;14759 P000.0015;15050 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3213343) 67108864, degreeTerms% "02586 1;02601 -1;05504 -1;07637 -1;07717 -1;10432 -1;09631 -1;10453 -1;12843 -1;13642 -1;09806 -1;13034 -1;11082 -1;13839 -1;13505 -1;13881 -1;14727 -1;15057 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02601 P000.0000;05504 P000.0025;07637 P000.0026;07717 P000.0027;10432 P000.0028;09631 P003.1154;10453 P000.0004;12843 P000.0006;13642 P000.0008;09806 P000.0018;13034 P000.0020;11082 P000.0022;13839 P000.0024;13505 P000.0045;13881 P000.0012;14727 P000.0014;15057 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (14877) 33554432, degreeTerms% "02586 1;02596 -1;05525 -1;07637 -1;09645 -1;10432 -1;07743 -1;10453 -1;12855 -1;13642 -1;09876 -1;13034 -1;13465 -1;13839 -1;11156 -1;13881 -1;14773 -1;15057 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02596 P000.0000;05525 P000.0029;07637 P000.0026;09645 P000.0030;10432 P000.0028;07743 P000.0003;10453 P000.0004;12855 P000.0007;13642 P000.0008;09876 P000.0019;13034 P000.0020;13465 P000.0023;13839 P000.0024;11156 P000.0011;13881 P000.0012;14773 P000.0015;15057 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4234691) 67108864, degreeTerms% "02586 1;02592 -1;06340 -1;07717 -1;09645 -1;10432 -1;12528 -1;12843 -1;12855 -1;13642 -1;10359 -1;11082 -1;13465 -1;13839 -1;14654 -1;14727 -1;14773 -1;15057 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02592 P000.0000;06340 P000.0032;07717 P000.0027;09645 P000.0030;10432 P000.0028;12528 P000.0005;12843 P000.0006;12855 P000.0007;13642 P000.0008;10359 P000.0021;11082 P000.0022;13465 P000.0023;13839 P000.0024;14654 P000.0033;14727 P000.0014;14773 P000.0015;15057 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2779463) 67108864, degreeTerms% "02586 1;02589 -1;06354 -1;09631 -1;07743 -1;10453 -1;12528 -1;12843 -1;12855 -1;13642 -1;10387 -1;13505 -1;11156 -1;13881 -1;14654 -1;14727 -1;14773 -1;15057 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02589 P000.0000;06354 P000.0001;09631 P003.1154;07743 P000.0003;10453 P000.0004;12528 P000.0005;12843 P000.0006;12855 P000.0007;13642 P000.0008;10387 P000.0009;13505 P000.0045;11156 P000.0011;13881 P000.0012;14654 P000.0033;14727 P000.0014;14773 P000.0015;15057 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02586 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2261777) 67108864, degreeTerms% "02586 1;02587 -1;08246 -1;09806 -1;09876 -1;13034 -1;10359 -1;11082 -1;13465 -1;13839 -1;10387 -1;13505 -1;11156 -1;13881 -1;14654 -1;14727 -1;14773 -1;15057 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02587 P000.0000;08246 P000.0017;09806 P000.0018;09876 P000.0019;13034 P000.0020;10359 P000.0021;11082 P000.0022;13465 P000.0023;13839 P000.0024;10387 P000.0009;13505 P000.0045;11156 P000.0011;13881 P000.0012;14654 P000.0033;14727 P000.0014;14773 P000.0015;15057 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3136629) 67108864, degreeTerms% "02607 1;02614 -1;05532 -1;07644 -1;07736 -1;10467 -2;09652 -1;12861 -1;13656 -1;09897 -1;13047 -1;11149 -1;13867 -2;13491 -1;14766 -1;15064 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02614 P000.0035;05532 P000.0025;07644 P000.0026;07736 P000.0027;10467 P000.0028;09652 P003.1154;10467 P000.0004;12861 P000.0006;13656 P000.0008;09897 P000.0018;13047 P000.0020;11149 P000.0022;13867 P000.0024;13491 P000.0045;13867 P000.0012;14766 P000.0014;15064 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3136629) 67108864, degreeTerms% "02607 1;02614 -1;05532 -1;07644 -1;09652 -1;10467 -2;07736 -1;12861 -1;13656 -1;09897 -1;13047 -1;13491 -1;13867 -2;11149 -1;14766 -1;15064 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02614 P000.0035;05532 P000.0025;07644 P000.0026;07736 P000.0027;10467 P000.0028;09652 P003.1154;10467 P000.0004;12861 P000.0006;13656 P000.0008;09897 P000.0018;13047 P000.0020;11149 P000.0022;13867 P000.0024;13491 P000.0045;13867 P000.0012;14766 P000.0014;15064 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-249195) 67108864, degreeTerms% "02607 1;02610 -1;06270 -1;07736 -1;09652 -1;10467 -1;12535 -1;12861 -2;13656 -1;10340 -1;11149 -1;13491 -1;13867 -1;14675 -1;14766 -2;15064 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02610 P000.0035;06270 P000.0032;07736 P000.0027;09652 P000.0030;10467 P000.0028;12535 P000.0005;12861 P000.0006;12861 P000.0007;13656 P000.0008;10340 P000.0040;11149 P000.0022;13491 P000.0023;13867 P000.0024;14675 P000.0047;14766 P000.0014;14766 P000.0015;15064 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-249195) 67108864, degreeTerms% "02607 1;02610 -1;06270 -1;09652 -1;07736 -1;10467 -1;12535 -1;12861 -2;13656 -1;10340 -1;13491 -1;11149 -1;13867 -1;14675 -1;14766 -2;15064 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02610 P000.0035;06270 P000.0032;07736 P000.0027;09652 P000.0030;10467 P000.0028;12535 P000.0005;12861 P000.0006;12861 P000.0007;13656 P000.0008;10340 P000.0040;11149 P000.0022;13491 P000.0023;13867 P000.0024;14675 P000.0047;14766 P000.0014;14766 P000.0015;15064 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02607 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3737025) 67108864, degreeTerms% "02607 1;02608 -1;08308 -1;09897 -2;13047 -1;10340 -2;11149 -2;13491 -2;13867 -2;14675 -1;14766 -2;15064 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02608 P000.0000;08308 P000.0017;09897 P000.0018;09897 P000.0019;13047 P000.0020;10340 P000.0040;11149 P000.0022;13491 P000.0023;13867 P000.0024;10340 P000.0034;13491 P000.0045;11149 P000.0011;13867 P000.0012;14675 P000.0047;14766 P000.0014;14766 P000.0015;15064 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-237871) 33554432, degreeTerms% "02620 1;02635 -1;05539 -1;07648 -1;07781 -1;10530 -1;09612 -1;10621 -1;12874 -1;13722 -1;09904 -1;13105 -1;11170 -1;13933 -1;13458 -1;13965 -1;14826 -1;15069 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02635 P000.0000;05539 P000.0025;07648 P000.0026;07781 P000.0027;10530 P000.0028;09612 P000.0002;10621 P000.0004;12874 P000.0006;13722 P000.0008;09904 P000.0018;13105 P000.0020;11170 P000.0022;13933 P000.0024;13458 P000.0010;13965 P000.0012;14826 P000.0014;15069 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (522817) 33554432, degreeTerms% "02620 1;02630 -1;05644 -1;07648 -1;09706 -1;10530 -1;07822 -1;10621 -1;12960 -1;13722 -1;10030 -1;13105 -1;13566 -1;13933 -1;11196 -1;13965 -1;14858 -1;15069 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02630 P000.0000;05644 P000.0029;07648 P000.0026;09706 P000.0030;10530 P000.0028;07822 P000.0003;10621 P000.0004;12960 P000.0007;13722 P000.0008;10030 P000.0019;13105 P000.0020;13566 P000.0023;13933 P000.0024;11196 P000.0011;13965 P000.0012;14858 P000.0015;15069 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1676257) 67108864, degreeTerms% "02620 1;02626 -1;06382 -1;07781 -1;09706 -1;10530 -1;12545 -1;12874 -1;12960 -1;13722 -1;10399 -1;11170 -1;13566 -1;13933 -1;14678 -1;14826 -1;14858 -1;15069 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02626 P000.0000;06382 P000.0032;07781 P000.0027;09706 P000.0030;10530 P000.0028;12545 P000.0005;12874 P000.0006;12960 P000.0007;13722 P000.0008;10399 P000.0021;11170 P000.0022;13566 P000.0023;13933 P000.0024;14678 P000.0013;14826 P000.0014;14858 P000.0015;15069 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01072
end

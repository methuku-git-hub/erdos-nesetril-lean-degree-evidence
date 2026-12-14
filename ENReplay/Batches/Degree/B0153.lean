module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09792
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (352525) 33554432, degreeTerms% "08296 1;08298 -1;18464 -1;19140 -1;25777 -1;26210 -1;25864 -1;26315 -1;30445 -2;30570 -2;20040 -1;20844 -1;28145 -1;30348 -1;36810 -1;36856 -1;28463 -1;32621 -1;37043 -1;37085 -1;37220 -1;37245 -1;37306 -2;37384 -2;29718 -1;33182 -1;37107 -1;37195 -1;37433 -1;37488 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08298 B09792.0;18464 B09792.1;19140 B09792.2;20040 B09792.3;20844 B09792.4;25777 B09792.5;26210 B09792.6;28145 B09792.7;30348 B09792.8;25864 B09792.9;26315 B09792.10;30445 B09792.11;30570 B09792.12;30445 B09792.13;30570 B09792.14;36810 B09792.15;36856 B09792.16;28463 B09792.17;32621 B09792.18;29718 B09792.19;33182 B09792.20;37043 B09792.21;37085 B09792.22;37107 B09792.23;37195 B09792.24;37220 B09792.25;37245 B09792.26;37306 B09792.27;37384 B09792.28;37306 B09792.29;37384 B09792.30;37433 B09792.31;37488 B09792.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-544851) 67108864, degreeTerms% "08296 1;08297 -1;25969 -1;32065 -1;27610 -2;32229 -2;28463 -2;32621 -2;29718 -2;33182 -2;34905 -1;37030 -1;37043 -2;37085 -2;37107 -2;37195 -2;37220 -1;37245 -1;37306 -2;37384 -2;37433 -1;37488 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08297 B09792.0;25969 B09792.33;32065 B09792.34;27610 B09792.35;32229 B09792.36;28463 B09792.17;32621 B09792.18;29718 B09792.19;33182 B09792.20;27610 B09792.37;32229 B09792.38;34905 B09792.39;37030 B09792.40;37043 B09792.21;37085 B09792.22;37107 B09792.23;37195 B09792.24;28463 B09792.41;32621 B09792.42;37043 B09792.43;37085 B09792.44;37220 B09792.25;37245 B09792.26;37306 B09792.27;37384 B09792.28;29718 B09792.45;33182 B09792.46;37107 B09792.47;37195 B09792.48;37306 B09792.29;37384 B09792.30;37433 B09792.31;37488 B09792.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-983145) 67108864, degreeTerms% "02566 1;02567 -1;08307 -1;09867 -1;10384 -1;11132 -1;09895 -1;13043 -1;13474 -1;13848 -1;10297 -1;13481 -1;14661 -1;14736 -1;11139 -1;13855 -1;14761 -1;15051 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02567 B09792.49;08307 B09792.50;09867 B09792.51;09895 B09792.52;13043 B09792.53;10384 B09792.54;11132 B09792.55;13474 B09792.56;13848 B09792.57;10297 B09792.58;13481 B09792.59;11139 B09792.60;13855 B09792.61;14661 B09792.62;14736 B09792.63;14761 B09792.64;15051 B09792.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3607) 524288, degreeTerms% "02566 1;02581 -1;05499 -1;09867 -1;07726 -1;11132 -1;07632 -1;13043 -1;10426 -1;13848 -1;09620 -1;13481 -1;12837 -1;14736 -1;10440 -1;13855 -1;13636 -1;15051 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02581 B09792.49;05499 B09792.66;07632 B09792.67;07726 B09792.68;10426 B09792.69;09620 B09792.70;10440 B09792.71;12837 B09792.72;13636 B09792.73;09867 B09792.51;13043 B09792.53;11132 B09792.55;13848 B09792.57;13481 B09792.59;13855 B09792.61;14736 B09792.63;15051 B09792.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1074667) 67108864, degreeTerms% "02566 1;02572 -1;06350 -1;10384 -1;07726 -1;11132 -1;09639 -1;13474 -1;10426 -1;13848 -1;12522 -1;14661 -1;12837 -1;14736 -1;12850 -1;14761 -1;13636 -1;15051 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02572 B09792.49;06350 B09792.74;07726 B09792.68;09639 B09792.75;10426 B09792.69;12522 B09792.76;12837 B09792.72;12850 B09792.77;13636 B09792.73;10384 B09792.54;11132 B09792.55;13474 B09792.56;13848 B09792.57;14661 B09792.62;14736 B09792.63;14761 B09792.64;15051 B09792.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (994895) 67108864, degreeTerms% "02566 1;02576 -1;05520 -1;09895 -1;07632 -1;13043 -1;09639 -1;13474 -1;10426 -1;13848 -1;07732 -1;11139 -1;10440 -1;13855 -1;12850 -1;14761 -1;13636 -1;15051 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02576 B09792.49;05520 B09792.78;07632 B09792.67;09639 B09792.75;10426 B09792.69;07732 B09792.79;10440 B09792.71;12850 B09792.77;13636 B09792.73;09895 B09792.52;13043 B09792.53;13474 B09792.56;13848 B09792.57;11139 B09792.60;13855 B09792.61;14761 B09792.64;15051 B09792.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-229697) 67108864, degreeTerms% "02566 1;02569 -1;06231 -1;10297 -1;09620 -1;13481 -1;12522 -1;14661 -1;12837 -1;14736 -1;07732 -1;11139 -1;10440 -1;13855 -1;12850 -1;14761 -1;13636 -1;15051 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02569 B09792.49;06231 B09792.80;09620 B09792.70;07732 B09792.79;10440 B09792.71;12522 B09792.76;12837 B09792.72;12850 B09792.77;13636 B09792.73;10297 B09792.58;13481 B09792.59;11139 B09792.60;13855 B09792.61;14661 B09792.62;14736 B09792.63;14761 B09792.64;15051 B09792.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3251305) 67108864, degreeTerms% "08301 1;08307 -1;17692 -1;19084 -1;19141 -1;20846 -1;19086 -1;26049 -1;26212 -1;30350 -1;19131 -1;26198 -1;26311 -1;30565 -1;20847 -1;30351 -1;30573 -1;36857 -1;32066 -1;32230 -1;32622 -1;33183 -1;32231 -1;37031 -1;37086 -1;37196 -1;32600 -1;37087 -1;37246 -1;37385 -1;33185 -1;37197 -1;37386 -1;37489 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08307 B09792.81;17692 B09792.82;19084 B09792.83;19141 B09792.2;20846 B09792.4;19086 B09792.84;26049 B09792.85;26212 B09792.6;30350 B09792.8;19131 B09792.86;26198 B09792.87;26311 B09792.88;30565 B09792.12;20847 B09792.89;30351 B09792.90;30573 B09792.14;36857 B09792.16;32066 B09792.34;32230 B09792.36;32622 B09792.18;33183 B09792.20;32231 B09792.38;37031 B09792.40;37086 B09792.22;37196 B09792.24;32600 B09792.42;37087 B09792.91;37246 B09792.26;37385 B09792.28;33185 B09792.46;37197 B09792.48;37386 B09792.30;37489 B09792.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-148657) 4194304, degreeTerms% "08301 1;08306 -1;18092 -1;19084 -1;20041 -1;20846 -1;24650 -1;26049 -1;28147 -1;30350 -1;25765 -1;26198 -1;30440 -1;30565 -1;28148 -1;30351 -1;36811 -1;36857 -1;27612 -1;32230 -1;29719 -1;33183 -1;34906 -1;37031 -1;37108 -1;37196 -1;37045 -1;37087 -1;37307 -1;37385 -1;37109 -1;37197 -1;37434 -1;37489 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08306 B09792.81;18092 B09792.92;19084 B09792.83;20041 B09792.3;20846 B09792.4;24650 B09792.93;26049 B09792.85;28147 B09792.7;30350 B09792.8;25765 B09792.94;26198 B09792.87;30440 B09792.11;30565 B09792.12;28148 B09792.95;30351 B09792.90;36811 B09792.15;36857 B09792.16;27612 B09792.35;32230 B09792.36;29719 B09792.19;33183 B09792.20;34906 B09792.39;37031 B09792.40;37108 B09792.23;37196 B09792.24;37045 B09792.96;37087 B09792.91;37307 B09792.27;37385 B09792.28;37109 B09792.47;37197 B09792.48;37434 B09792.31;37489 B09792.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-327697) 67108864, degreeTerms% "08301 1;08305 -1;18465 -1;19141 -1;20041 -1;20846 -1;25779 -1;26212 -1;28147 -1;30350 -1;25860 -1;26311 -1;30440 -1;30565 -1;30447 -1;30573 -1;36811 -1;36857 -1;28464 -1;32622 -1;29719 -1;33183 -1;37044 -1;37086 -1;37108 -1;37196 -1;37221 -1;37246 -1;37307 -1;37385 -1;37308 -1;37386 -1;37434 -1;37489 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08305 B09792.81;18465 B09792.1;19141 B09792.2;20041 B09792.3;20846 B09792.4;25779 B09792.5;26212 B09792.6;28147 B09792.7;30350 B09792.8;25860 B09792.97;26311 B09792.88;30440 B09792.11;30565 B09792.12;30447 B09792.13;30573 B09792.14;36811 B09792.15;36857 B09792.16;28464 B09792.17;32622 B09792.18;29719 B09792.19;33183 B09792.20;37044 B09792.21;37086 B09792.22;37108 B09792.23;37196 B09792.24;37221 B09792.25;37246 B09792.26;37307 B09792.27;37385 B09792.28;37308 B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-329325) 67108864, degreeTerms% "08301 1;08304 -1;18096 -1;19086 -1;24650 -1;26049 -1;25779 -1;26212 -1;28147 -1;30350 -1;20042 -1;20847 -1;28148 -1;30351 -1;30447 -1;30573 -1;36811 -1;36857 -1;27616 -1;32231 -1;34906 -1;37031 -1;37044 -1;37086 -1;37108 -1;37196 -1;29721 -1;33185 -1;37109 -1;37197 -1;37308 -1;37386 -1;37434 -1;37489 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08304 B09792.81;18096 B09792.98;19086 B09792.84;24650 B09792.93;26049 B09792.85;25779 B09792.5;26212 B09792.6;28147 B09792.7;30350 B09792.8;20042 B09792.99;20847 B09792.89;28148 B09792.95;30351 B09792.90;30447 B09792.13;30573 B09792.14;36811 B09792.15;36857 B09792.16;27616 B09792.37;32231 B09792.38;34906 B09792.39;37031 B09792.40;37044 B09792.21;37086 B09792.22;37108 B09792.23;37196 B09792.24;29721 B09792.45;33185 B09792.46;37109 B09792.47;37197 B09792.48;37308 B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2421963) 33554432, degreeTerms% "08301 1;08303 -1;18437 -1;19131 -1;25765 -1;26198 -1;25860 -1;26311 -1;30440 -1;30565 -1;20042 -1;20847 -1;28148 -1;30351 -1;30447 -1;30573 -1;36811 -1;36857 -1;28437 -1;32600 -1;37045 -1;37087 -1;37221 -1;37246 -1;37307 -1;37385 -1;29721 -1;33185 -1;37109 -1;37197 -1;37308 -1;37386 -1;37434 -1;37489 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08303 B09792.81;18437 B09792.100;19131 B09792.86;25765 B09792.94;26198 B09792.87;25860 B09792.97;26311 B09792.88;30440 B09792.11;30565 B09792.12;20042 B09792.99;20847 B09792.89;28148 B09792.95;30351 B09792.90;30447 B09792.13;30573 B09792.14;36811 B09792.15;36857 B09792.16;28437 B09792.41;32600 B09792.42;37045 B09792.96;37087 B09792.91;37221 B09792.25;37246 B09792.26;37307 B09792.27;37385 B09792.28;29721 B09792.45;33185 B09792.46;37109 B09792.47;37197 B09792.48;37308 B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2704601) 67108864, degreeTerms% "08301 1;08302 -1;25970 -1;32066 -1;27612 -1;32230 -1;28464 -1;32622 -1;29719 -1;33183 -1;27616 -1;32231 -1;34906 -1;37031 -1;37044 -1;37086 -1;37108 -1;37196 -1;28437 -1;32600 -1;37045 -1;37087 -1;37221 -1;37246 -1;37307 -1;37385 -1;29721 -1;33185 -1;37109 -1;37197 -1;37308 -1;37386 -1;37434 -1;37489 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08302 B09792.81;25970 B09792.33;32066 B09792.34;27612 B09792.35;32230 B09792.36;28464 B09792.17;32622 B09792.18;29719 B09792.19;33183 B09792.20;27616 B09792.37;32231 B09792.38;34906 B09792.39;37031 B09792.40;37044 B09792.21;37086 B09792.22;37108 B09792.23;37196 B09792.24;28437 B09792.41;32600 B09792.42;37045 B09792.96;37087 B09792.91;37221 B09792.25;37246 B09792.26;37307 B09792.27;37385 B09792.28;29721 B09792.45;33185 B09792.46;37109 B09792.47;37197 B09792.48;37308 B09792.29;37386 B09792.30;37434 B09792.31;37489 B09792.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1848035) 67108864, degreeTerms% "02608 1;02609 -1;08312 -1;09902 -2;10345 -2;11153 -2;13049 -1;13493 -2;13869 -2;14677 -1;14768 -2;15065 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02609 B09792.49;08312 B09792.50;09902 B09792.51;09902 B09792.52;13049 B09792.53;10345 B09792.101;11153 B09792.55;13493 B09792.56;13869 B09792.57;10345 B09792.102;13493 B09792.59;11153 B09792.60;13869 B09792.61;14677 B09792.62;14768 B09792.63;14768 B09792.64;15065 B09792.65"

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

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1153909) 67108864, degreeTerms% "02608 1;02615 -1;05534 -1;09902 -1;07739 -1;11153 -1;07645 -1;13049 -1;10468 -2;13869 -2;09653 -1;13493 -1;12862 -1;14768 -1;13657 -1;15065 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02615 B09792.103;05534 B09792.66;07645 B09792.67;07739 B09792.68;10468 B09792.69;09653 B09792.70;10468 B09792.71;12862 B09792.72;13657 B09792.73;09902 B09792.51;13049 B09792.53;11153 B09792.55;13869 B09792.57;13493 B09792.59;13869 B09792.61;14768 B09792.63;15065 B09792.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1069211) 33554432, degreeTerms% "02608 1;02611 -1;06273 -1;10345 -1;07739 -1;11153 -1;09653 -1;13493 -1;10468 -1;13869 -1;12536 -1;14677 -1;12862 -2;14768 -2;13657 -1;15065 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02611 B09792.103;06273 B09792.74;07739 B09792.68;09653 B09792.75;10468 B09792.69;12536 B09792.76;12862 B09792.72;12862 B09792.77;13657 B09792.73;10345 B09792.101;11153 B09792.55;13493 B09792.56;13869 B09792.57;14677 B09792.62;14768 B09792.63;14768 B09792.64;15065 B09792.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows09792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1153909) 67108864, degreeTerms% "02608 1;02615 -1;05534 -1;09902 -1;07645 -1;13049 -1;09653 -1;13493 -1;10468 -2;13869 -2;07739 -1;11153 -1;12862 -1;14768 -1;13657 -1;15065 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02615 B09792.103;05534 B09792.66;07645 B09792.67;07739 B09792.68;10468 B09792.69;09653 B09792.70;10468 B09792.71;12862 B09792.72;13657 B09792.73;09902 B09792.51;13049 B09792.53;11153 B09792.55;13869 B09792.57;13493 B09792.59;13869 B09792.61;14768 B09792.63;15065 B09792.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1069211) 33554432, degreeTerms% "02608 1;02611 -1;06273 -1;10345 -1;09653 -1;13493 -1;12536 -1;14677 -1;12862 -2;14768 -2;07739 -1;11153 -1;10468 -1;13869 -1;13657 -1;15065 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02611 B09792.103;06273 B09792.74;07739 B09792.68;09653 B09792.75;10468 B09792.69;12536 B09792.76;12862 B09792.72;12862 B09792.77;13657 B09792.73;10345 B09792.101;11153 B09792.55;13493 B09792.56;13869 B09792.57;14677 B09792.62;14768 B09792.63;14768 B09792.64;15065 B09792.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (65261) 33554432, degreeTerms% "08308 1;08312 -1;17693 -1;19087 -2;19135 -2;20849 -2;26051 -1;26203 -2;30353 -2;26306 -1;30572 -2;36858 -1;32067 -1;32232 -2;32608 -2;33186 -2;37032 -1;37088 -2;37198 -2;37247 -1;37387 -2;37490 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08312 B09792.0;17693 B09792.82;19087 B09792.83;19135 B09792.2;20849 B09792.4;19087 B09792.84;26051 B09792.85;26203 B09792.6;30353 B09792.8;19135 B09792.86;26203 B09792.87;26306 B09792.10;30572 B09792.12;20849 B09792.89;30353 B09792.90;30572 B09792.14;36858 B09792.16;32067 B09792.34;32232 B09792.36;32608 B09792.18;33186 B09792.20;32232 B09792.38;37032 B09792.40;37088 B09792.22;37198 B09792.24;32608 B09792.42;37088 B09792.44;37247 B09792.104;37387 B09792.28;33186 B09792.46;37198 B09792.48;37387 B09792.30;37490 B09792.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-719645) 33554432, degreeTerms% "08308 1;08311 -1;18097 -1;19087 -1;20043 -1;20849 -1;24653 -1;26051 -1;28150 -2;30353 -2;25770 -1;26203 -1;30446 -1;30572 -1;36812 -1;36858 -1;27617 -1;32232 -1;29722 -1;33186 -1;34909 -1;37032 -1;37110 -2;37198 -2;37046 -1;37088 -1;37309 -1;37387 -1;37435 -1;37490 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08311 B09792.0;18097 B09792.92;19087 B09792.83;20043 B09792.3;20849 B09792.4;24653 B09792.93;26051 B09792.85;28150 B09792.7;30353 B09792.8;25770 B09792.94;26203 B09792.87;30446 B09792.11;30572 B09792.12;28150 B09792.95;30353 B09792.90;36812 B09792.15;36858 B09792.16;27617 B09792.35;32232 B09792.36;29722 B09792.19;33186 B09792.20;34909 B09792.39;37032 B09792.40;37110 B09792.23;37198 B09792.24;37046 B09792.43;37088 B09792.44;37309 B09792.27;37387 B09792.28;37110 B09792.47;37198 B09792.48;37435 B09792.31;37490 B09792.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-173279) 8388608, degreeTerms% "08308 1;08310 -1;18444 -1;19135 -1;20043 -1;20849 -1;25770 -1;26203 -1;28150 -1;30353 -1;25855 -1;26306 -1;30446 -2;30572 -2;36812 -1;36858 -1;28452 -1;32608 -1;29722 -1;33186 -1;37046 -1;37088 -1;37110 -1;37198 -1;37222 -1;37247 -1;37309 -2;37387 -2;37435 -1;37490 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08310 B09792.0;18444 B09792.1;19135 B09792.2;20043 B09792.3;20849 B09792.4;25770 B09792.5;26203 B09792.6;28150 B09792.7;30353 B09792.8;25855 B09792.9;26306 B09792.10;30446 B09792.11;30572 B09792.12;30446 B09792.13;30572 B09792.14;36812 B09792.15;36858 B09792.16;28452 B09792.17;32608 B09792.18;29722 B09792.19;33186 B09792.20;37046 B09792.21;37088 B09792.22;37110 B09792.23;37198 B09792.24;37222 B09792.105;37247 B09792.104;37309 B09792.27;37387 B09792.28;37309 B09792.29;37387 B09792.30;37435 B09792.31;37490 B09792.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-719645) 33554432, degreeTerms% "08308 1;08311 -1;18097 -1;19087 -1;24653 -1;26051 -1;25770 -1;26203 -1;28150 -2;30353 -2;20043 -1;20849 -1;30446 -1;30572 -1;36812 -1;36858 -1;27617 -1;32232 -1;34909 -1;37032 -1;37046 -1;37088 -1;37110 -2;37198 -2;29722 -1;33186 -1;37309 -1;37387 -1;37435 -1;37490 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08311 B09792.0;18097 B09792.92;19087 B09792.83;20043 B09792.3;20849 B09792.4;24653 B09792.93;26051 B09792.85;28150 B09792.7;30353 B09792.8;25770 B09792.94;26203 B09792.87;30446 B09792.11;30572 B09792.12;28150 B09792.95;30353 B09792.90;36812 B09792.15;36858 B09792.16;27617 B09792.35;32232 B09792.36;29722 B09792.19;33186 B09792.20;34909 B09792.39;37032 B09792.40;37110 B09792.23;37198 B09792.24;37046 B09792.43;37088 B09792.44;37309 B09792.27;37387 B09792.28;37110 B09792.47;37198 B09792.48;37435 B09792.31;37490 B09792.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-173279) 8388608, degreeTerms% "08308 1;08310 -1;18444 -1;19135 -1;25770 -1;26203 -1;25855 -1;26306 -1;30446 -2;30572 -2;20043 -1;20849 -1;28150 -1;30353 -1;36812 -1;36858 -1;28452 -1;32608 -1;37046 -1;37088 -1;37222 -1;37247 -1;37309 -2;37387 -2;29722 -1;33186 -1;37110 -1;37198 -1;37435 -1;37490 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08310 B09792.0;18444 B09792.1;19135 B09792.2;20043 B09792.3;20849 B09792.4;25770 B09792.5;26203 B09792.6;28150 B09792.7;30353 B09792.8;25855 B09792.9;26306 B09792.10;30446 B09792.11;30572 B09792.12;30446 B09792.13;30572 B09792.14;36812 B09792.15;36858 B09792.16;28452 B09792.17;32608 B09792.18;29722 B09792.19;33186 B09792.20;37046 B09792.21;37088 B09792.22;37110 B09792.23;37198 B09792.24;37222 B09792.105;37247 B09792.104;37309 B09792.27;37387 B09792.28;37309 B09792.29;37387 B09792.30;37435 B09792.31;37490 B09792.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6913783) 67108864, degreeTerms% "08308 1;08309 -1;25972 -1;32067 -1;27617 -2;32232 -2;28452 -2;32608 -2;29722 -2;33186 -2;34909 -1;37032 -1;37046 -2;37088 -2;37110 -2;37198 -2;37222 -1;37247 -1;37309 -2;37387 -2;37435 -1;37490 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08309 B09792.0;25972 B09792.33;32067 B09792.34;27617 B09792.35;32232 B09792.36;28452 B09792.17;32608 B09792.18;29722 B09792.19;33186 B09792.20;27617 B09792.37;32232 B09792.38;34909 B09792.39;37032 B09792.40;37046 B09792.21;37088 B09792.22;37110 B09792.23;37198 B09792.24;28452 B09792.41;32608 B09792.42;37046 B09792.43;37088 B09792.44;37222 B09792.105;37247 B09792.104;37309 B09792.27;37387 B09792.28;29722 B09792.45;33186 B09792.46;37110 B09792.47;37198 B09792.48;37309 B09792.29;37387 B09792.30;37435 B09792.31;37490 B09792.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-223345) 67108864, degreeTerms% "02621 1;02622 -1;08319 -1;09909 -1;10403 -1;11173 -1;10035 -1;13107 -1;13568 -1;13935 -1;10279 -1;13461 -1;14680 -1;14828 -1;11200 -1;13967 -1;14859 -1;15070 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02622 B09792.49;08319 B09792.50;09909 B09792.51;10035 B09792.52;13107 B09792.53;10403 B09792.54;11173 B09792.55;13568 B09792.56;13935 B09792.57;10279 B09792.58;13461 B09792.106;11200 B09792.60;13967 B09792.61;14680 B09792.62;14828 B09792.63;14859 B09792.107;15070 B09792.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (60955) 4194304, degreeTerms% "02621 1;02636 -1;05541 -1;09909 -1;07784 -1;11173 -1;07649 -1;13107 -1;10531 -1;13935 -1;09614 -1;13461 -1;12875 -1;14828 -1;10622 -1;13967 -1;13723 -1;15070 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02636 B09792.49;05541 B09792.66;07649 B09792.67;07784 B09792.68;10531 B09792.69;09614 B09792.108;10622 B09792.71;12875 B09792.72;13723 B09792.73;09909 B09792.51;13107 B09792.53;11173 B09792.55;13935 B09792.57;13461 B09792.106;13967 B09792.61;14828 B09792.63;15070 B09792.65"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-754381) 33554432, degreeTerms% "02621 1;02627 -1;06385 -1;10403 -1;07784 -1;11173 -1;09707 -1;13568 -1;10531 -1;13935 -1;12546 -1;14680 -1;12875 -1;14828 -1;12961 -1;14859 -1;13723 -1;15070 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02627 B09792.49;06385 B09792.74;07784 B09792.68;09707 B09792.75;10531 B09792.69;12546 B09792.76;12875 B09792.72;12961 B09792.77;13723 B09792.73;10403 B09792.54;11173 B09792.55;13568 B09792.56;13935 B09792.57;14680 B09792.62;14828 B09792.63;14859 B09792.107;15070 B09792.65"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-118177) 67108864, degreeTerms% "02621 1;02631 -1;05646 -1;10035 -1;07649 -1;13107 -1;09707 -1;13568 -1;10531 -1;13935 -1;07824 -1;11200 -1;10622 -1;13967 -1;12961 -1;14859 -1;13723 -1;15070 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02631 B09792.49;05646 B09792.78;07649 B09792.67;09707 B09792.75;10531 B09792.69;07824 B09792.79;10622 B09792.71;12961 B09792.77;13723 B09792.73;10035 B09792.52;13107 B09792.53;13568 B09792.56;13935 B09792.57;11200 B09792.60;13967 B09792.61;14859 B09792.107;15070 B09792.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-434513) 67108864, degreeTerms% "02621 1;02624 -1;06210 -1;10279 -1;09614 -1;13461 -1;12546 -1;14680 -1;12875 -1;14828 -1;07824 -1;11200 -1;10622 -1;13967 -1;12961 -1;14859 -1;13723 -1;15070 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02624 B09792.49;06210 B09792.80;09614 B09792.108;07824 B09792.79;10622 B09792.71;12546 B09792.76;12875 B09792.72;12961 B09792.77;13723 B09792.73;10279 B09792.58;13461 B09792.106;11200 B09792.60;13967 B09792.61;14680 B09792.62;14828 B09792.63;14859 B09792.107;15070 B09792.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1537597) 67108864, degreeTerms% "08313 1;08319 -1;17694 -1;19088 -1;19142 -1;20850 -1;19095 -1;26052 -1;26215 -1;30355 -1;19128 -1;26195 -1;26307 -1;30564 -1;20853 -1;30359 -1;30582 -1;36859 -1;32070 -1;32237 -1;32627 -1;33191 -1;32244 -1;37033 -1;37089 -1;37199 -1;32597 -1;37085 -1;37248 -1;37388 -1;33206 -1;37202 -1;37391 -1;37491 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08319 B09792.81;17694 B09792.82;19088 B09792.83;19142 B09792.2;20850 B09792.4;19095 B09792.84;26052 B09792.85;26215 B09792.6;30355 B09792.8;19128 B09792.86;26195 B09792.87;26307 B09792.88;30564 B09792.12;20853 B09792.89;30359 B09792.90;30582 B09792.14;36859 B09792.16;32070 B09792.34;32237 B09792.36;32627 B09792.18;33191 B09792.20;32244 B09792.38;37033 B09792.40;37089 B09792.22;37199 B09792.24;32597 B09792.42;37085 B09792.91;37248 B09792.109;37388 B09792.28;33206 B09792.46;37202 B09792.48;37391 B09792.30;37491 B09792.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-354177) 16777216, degreeTerms% "08313 1;08318 -1;18098 -1;19088 -1;20046 -1;20850 -1;24662 -1;26052 -1;28162 -1;30355 -1;25762 -1;26195 -1;30438 -1;30564 -1;28169 -1;30359 -1;36813 -1;36859 -1;27619 -1;32237 -1;29726 -1;33191 -1;34910 -1;37033 -1;37115 -1;37199 -1;37043 -1;37085 -1;37310 -1;37388 -1;37121 -1;37202 -1;37436 -1;37491 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08318 B09792.81;18098 B09792.92;19088 B09792.83;20046 B09792.3;20850 B09792.4;24662 B09792.93;26052 B09792.85;28162 B09792.7;30355 B09792.8;25762 B09792.94;26195 B09792.87;30438 B09792.11;30564 B09792.12;28169 B09792.95;30359 B09792.90;36813 B09792.15;36859 B09792.16;27619 B09792.35;32237 B09792.36;29726 B09792.19;33191 B09792.20;34910 B09792.39;37033 B09792.40;37115 B09792.23;37199 B09792.24;37043 B09792.96;37085 B09792.91;37310 B09792.27;37388 B09792.28;37121 B09792.47;37202 B09792.48;37436 B09792.31;37491 B09792.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3034691) 67108864, degreeTerms% "08313 1;08317 -1;18466 -1;19142 -1;20046 -1;20850 -1;25782 -1;26215 -1;28162 -1;30355 -1;25856 -1;26307 -1;30438 -1;30564 -1;30453 -1;30582 -1;36813 -1;36859 -1;28468 -1;32627 -1;29726 -1;33191 -1;37051 -1;37089 -1;37115 -1;37199 -1;37223 -1;37248 -1;37310 -1;37388 -1;37313 -1;37391 -1;37436 -1;37491 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08317 B09792.81;18466 B09792.1;19142 B09792.2;20046 B09792.3;20850 B09792.4;25782 B09792.5;26215 B09792.6;28162 B09792.7;30355 B09792.8;25856 B09792.97;26307 B09792.88;30438 B09792.11;30564 B09792.12;30453 B09792.13;30582 B09792.14;36813 B09792.15;36859 B09792.16;28468 B09792.17;32627 B09792.18;29726 B09792.19;33191 B09792.20;37051 B09792.21;37089 B09792.22;37115 B09792.23;37199 B09792.24;37223 B09792.110;37248 B09792.109;37310 B09792.27;37388 B09792.28;37313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-854765) 67108864, degreeTerms% "08313 1;08316 -1;18116 -1;19095 -1;24662 -1;26052 -1;25782 -1;26215 -1;28162 -1;30355 -1;20053 -1;20853 -1;28169 -1;30359 -1;30453 -1;30582 -1;36813 -1;36859 -1;27626 -1;32244 -1;34910 -1;37033 -1;37051 -1;37089 -1;37115 -1;37199 -1;29739 -1;33206 -1;37121 -1;37202 -1;37313 -1;37391 -1;37436 -1;37491 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08316 B09792.81;18116 B09792.98;19095 B09792.84;24662 B09792.93;26052 B09792.85;25782 B09792.5;26215 B09792.6;28162 B09792.7;30355 B09792.8;20053 B09792.99;20853 B09792.89;28169 B09792.95;30359 B09792.90;30453 B09792.13;30582 B09792.14;36813 B09792.15;36859 B09792.16;27626 B09792.111;32244 B09792.38;34910 B09792.39;37033 B09792.40;37051 B09792.21;37089 B09792.22;37115 B09792.23;37199 B09792.24;29739 B09792.45;33206 B09792.46;37121 B09792.47;37202 B09792.48;37313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (408891) 67108864, degreeTerms% "08313 1;08315 -1;18431 -1;19128 -1;25762 -1;26195 -1;25856 -1;26307 -1;30438 -1;30564 -1;20053 -1;20853 -1;28169 -1;30359 -1;30453 -1;30582 -1;36813 -1;36859 -1;28433 -1;32597 -1;37043 -1;37085 -1;37223 -1;37248 -1;37310 -1;37388 -1;29739 -1;33206 -1;37121 -1;37202 -1;37313 -1;37391 -1;37436 -1;37491 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08315 B09792.81;18431 B09792.100;19128 B09792.86;25762 B09792.94;26195 B09792.87;25856 B09792.97;26307 B09792.88;30438 B09792.11;30564 B09792.12;20053 B09792.99;20853 B09792.89;28169 B09792.95;30359 B09792.90;30453 B09792.13;30582 B09792.14;36813 B09792.15;36859 B09792.16;28433 B09792.41;32597 B09792.42;37043 B09792.96;37085 B09792.91;37223 B09792.110;37248 B09792.109;37310 B09792.27;37388 B09792.28;29739 B09792.45;33206 B09792.46;37121 B09792.47;37202 B09792.48;37313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-794101) 8388608, degreeTerms% "08313 1;08314 -1;25973 -1;32070 -1;27619 -1;32237 -1;28468 -1;32627 -1;29726 -1;33191 -1;27626 -1;32244 -1;34910 -1;37033 -1;37051 -1;37089 -1;37115 -1;37199 -1;28433 -1;32597 -1;37043 -1;37085 -1;37223 -1;37248 -1;37310 -1;37388 -1;29739 -1;33206 -1;37121 -1;37202 -1;37313 -1;37391 -1;37436 -1;37491 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08314 B09792.81;25973 B09792.33;32070 B09792.34;27619 B09792.35;32237 B09792.36;28468 B09792.17;32627 B09792.18;29726 B09792.19;33191 B09792.20;27626 B09792.111;32244 B09792.38;34910 B09792.39;37033 B09792.40;37051 B09792.21;37089 B09792.22;37115 B09792.23;37199 B09792.24;28433 B09792.41;32597 B09792.42;37043 B09792.96;37085 B09792.91;37223 B09792.110;37248 B09792.109;37310 B09792.27;37388 B09792.28;29739 B09792.45;33206 B09792.46;37121 B09792.47;37202 B09792.48;37313 B09792.29;37391 B09792.30;37436 B09792.31;37491 B09792.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2990835) 33554432, degreeTerms% "02663 1;02664 -1;08324 -1;09937 -2;10304 -2;11180 -2;13113 -1;13494 -2;13941 -2;14683 -1;14839 -2;15084 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02664 B09792.49;08324 B09792.50;09937 B09792.51;09937 B09792.52;13113 B09792.53;10304 B09792.54;11180 B09792.55;13494 B09792.112;13941 B09792.57;10304 B09792.58;13494 B09792.106;11180 B09792.60;13941 B09792.61;14683 B09792.113;14839 B09792.63;14839 B09792.64;15084 B09792.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-69545) 4194304, degreeTerms% "02663 1;02670 -1;05562 -1;09937 -1;07797 -1;11180 -1;07662 -1;13113 -1;10545 -2;13941 -2;09654 -1;13494 -1;12895 -1;14839 -1;13737 -1;15084 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02670 B09792.103;05562 B09792.66;07662 B09792.67;07797 B09792.68;10545 B09792.69;09654 B09792.108;10545 B09792.71;12895 B09792.72;13737 B09792.73;09937 B09792.51;13113 B09792.53;11180 B09792.55;13941 B09792.57;13494 B09792.106;13941 B09792.61;14839 B09792.63;15084 B09792.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-342467) 67108864, degreeTerms% "02663 1;02666 -1;06245 -1;10304 -1;07797 -1;11180 -1;09654 -1;13494 -1;10545 -1;13941 -1;12557 -1;14683 -1;12895 -2;14839 -2;13737 -1;15084 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02666 B09792.103;06245 B09792.74;07797 B09792.68;09654 B09792.114;10545 B09792.69;12557 B09792.76;12895 B09792.72;12895 B09792.77;13737 B09792.73;10304 B09792.54;11180 B09792.55;13494 B09792.112;13941 B09792.57;14683 B09792.113;14839 B09792.63;14839 B09792.64;15084 B09792.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-69545) 4194304, degreeTerms% "02663 1;02670 -1;05562 -1;09937 -1;07662 -1;13113 -1;09654 -1;13494 -1;10545 -2;13941 -2;07797 -1;11180 -1;12895 -1;14839 -1;13737 -1;15084 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02670 B09792.103;05562 B09792.66;07662 B09792.67;07797 B09792.68;10545 B09792.69;09654 B09792.108;10545 B09792.71;12895 B09792.72;13737 B09792.73;09937 B09792.51;13113 B09792.53;11180 B09792.55;13941 B09792.57;13494 B09792.106;13941 B09792.61;14839 B09792.63;15084 B09792.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-342467) 67108864, degreeTerms% "02663 1;02666 -1;06245 -1;10304 -1;09654 -1;13494 -1;12557 -1;14683 -1;12895 -2;14839 -2;07797 -1;11180 -1;10545 -1;13941 -1;13737 -1;15084 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02666 B09792.103;06245 B09792.74;07797 B09792.68;09654 B09792.114;10545 B09792.69;12557 B09792.76;12895 B09792.72;12895 B09792.77;13737 B09792.73;10304 B09792.54;11180 B09792.55;13494 B09792.112;13941 B09792.57;14683 B09792.113;14839 B09792.63;14839 B09792.64;15084 B09792.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-725607) 67108864, degreeTerms% "08320 1;08324 -1;17695 -1;19090 -2;19132 -2;20851 -2;26054 -1;26200 -2;30356 -2;26309 -1;30568 -2;36860 -1;32071 -1;32238 -2;32601 -2;33193 -2;37034 -1;37088 -2;37200 -2;37249 -1;37389 -2;37492 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08324 B09792.0;17695 B09792.82;19090 B09792.83;19132 B09792.2;20851 B09792.4;19090 B09792.84;26054 B09792.85;26200 B09792.6;30356 B09792.8;19132 B09792.86;26200 B09792.87;26309 B09792.10;30568 B09792.12;20851 B09792.89;30356 B09792.90;30568 B09792.14;36860 B09792.16;32071 B09792.34;32238 B09792.36;32601 B09792.18;33193 B09792.20;32238 B09792.38;37034 B09792.40;37088 B09792.115;37200 B09792.24;32601 B09792.42;37088 B09792.91;37249 B09792.104;37389 B09792.28;33193 B09792.46;37200 B09792.48;37389 B09792.30;37492 B09792.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1240493) 16777216, degreeTerms% "08320 1;08323 -1;18102 -1;19090 -1;20048 -1;20851 -1;24664 -1;26054 -1;28163 -2;30356 -2;25767 -1;26200 -1;30443 -1;30568 -1;36814 -1;36860 -1;27623 -1;32238 -1;29728 -1;33193 -1;34912 -1;37034 -1;37116 -2;37200 -2;37046 -1;37088 -1;37311 -1;37389 -1;37437 -1;37492 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08323 B09792.0;18102 B09792.92;19090 B09792.83;20048 B09792.3;20851 B09792.4;24664 B09792.93;26054 B09792.85;28163 B09792.7;30356 B09792.8;25767 B09792.94;26200 B09792.87;30443 B09792.11;30568 B09792.12;28163 B09792.95;30356 B09792.90;36814 B09792.15;36860 B09792.16;27623 B09792.35;32238 B09792.36;29728 B09792.19;33193 B09792.20;34912 B09792.39;37034 B09792.40;37116 B09792.23;37200 B09792.24;37046 B09792.96;37088 B09792.91;37311 B09792.27;37389 B09792.28;37116 B09792.47;37200 B09792.48;37437 B09792.31;37492 B09792.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2767895) 67108864, degreeTerms% "08320 1;08322 -1;18438 -1;19132 -1;20048 -1;20851 -1;25767 -1;26200 -1;28163 -1;30356 -1;25858 -1;26309 -1;30443 -2;30568 -2;36814 -1;36860 -1;28438 -1;32601 -1;29728 -1;33193 -1;37046 -1;37088 -1;37116 -1;37200 -1;37224 -1;37249 -1;37311 -2;37389 -2;37437 -1;37492 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08322 B09792.0;18438 B09792.1;19132 B09792.2;20048 B09792.3;20851 B09792.4;25767 B09792.5;26200 B09792.6;28163 B09792.7;30356 B09792.8;25858 B09792.9;26309 B09792.10;30443 B09792.11;30568 B09792.12;30443 B09792.13;30568 B09792.14;36814 B09792.15;36860 B09792.16;28438 B09792.17;32601 B09792.18;29728 B09792.19;33193 B09792.20;37046 B09792.116;37088 B09792.115;37116 B09792.23;37200 B09792.24;37224 B09792.105;37249 B09792.104;37311 B09792.27;37389 B09792.28;37311 B09792.29;37389 B09792.30;37437 B09792.31;37492 B09792.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1240493) 16777216, degreeTerms% "08320 1;08323 -1;18102 -1;19090 -1;24664 -1;26054 -1;25767 -1;26200 -1;28163 -2;30356 -2;20048 -1;20851 -1;30443 -1;30568 -1;36814 -1;36860 -1;27623 -1;32238 -1;34912 -1;37034 -1;37046 -1;37088 -1;37116 -2;37200 -2;29728 -1;33193 -1;37311 -1;37389 -1;37437 -1;37492 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08323 B09792.0;18102 B09792.92;19090 B09792.83;20048 B09792.3;20851 B09792.4;24664 B09792.93;26054 B09792.85;28163 B09792.7;30356 B09792.8;25767 B09792.94;26200 B09792.87;30443 B09792.11;30568 B09792.12;28163 B09792.95;30356 B09792.90;36814 B09792.15;36860 B09792.16;27623 B09792.35;32238 B09792.36;29728 B09792.19;33193 B09792.20;34912 B09792.39;37034 B09792.40;37116 B09792.23;37200 B09792.24;37046 B09792.96;37088 B09792.91;37311 B09792.27;37389 B09792.28;37116 B09792.47;37200 B09792.48;37437 B09792.31;37492 B09792.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2767895) 67108864, degreeTerms% "08320 1;08322 -1;18438 -1;19132 -1;25767 -1;26200 -1;25858 -1;26309 -1;30443 -2;30568 -2;20048 -1;20851 -1;28163 -1;30356 -1;36814 -1;36860 -1;28438 -1;32601 -1;37046 -1;37088 -1;37224 -1;37249 -1;37311 -2;37389 -2;29728 -1;33193 -1;37116 -1;37200 -1;37437 -1;37492 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08322 B09792.0;18438 B09792.1;19132 B09792.2;20048 B09792.3;20851 B09792.4;25767 B09792.5;26200 B09792.6;28163 B09792.7;30356 B09792.8;25858 B09792.9;26309 B09792.10;30443 B09792.11;30568 B09792.12;30443 B09792.13;30568 B09792.14;36814 B09792.15;36860 B09792.16;28438 B09792.17;32601 B09792.18;29728 B09792.19;33193 B09792.20;37046 B09792.116;37088 B09792.115;37116 B09792.23;37200 B09792.24;37224 B09792.105;37249 B09792.104;37311 B09792.27;37389 B09792.28;37311 B09792.29;37389 B09792.30;37437 B09792.31;37492 B09792.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-15520377) 67108864, degreeTerms% "08320 1;08321 -1;25975 -1;32071 -1;27623 -2;32238 -2;28438 -2;32601 -2;29728 -2;33193 -2;34912 -1;37034 -1;37046 -2;37088 -2;37116 -2;37200 -2;37224 -1;37249 -1;37311 -2;37389 -2;37437 -1;37492 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08321 B09792.0;25975 B09792.33;32071 B09792.34;27623 B09792.35;32238 B09792.36;28438 B09792.17;32601 B09792.18;29728 B09792.19;33193 B09792.20;27623 B09792.37;32238 B09792.38;34912 B09792.39;37034 B09792.40;37046 B09792.116;37088 B09792.115;37116 B09792.23;37200 B09792.24;28438 B09792.41;32601 B09792.42;37046 B09792.96;37088 B09792.91;37224 B09792.105;37249 B09792.104;37311 B09792.27;37389 B09792.28;29728 B09792.45;33193 B09792.46;37116 B09792.47;37200 B09792.48;37311 B09792.29;37389 B09792.30;37437 B09792.31;37492 B09792.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-232085) 67108864, degreeTerms% "02697 1;02698 -1;08331 -1;09944 -1;10352 -1;11186 -1;10042 -1;13117 -1;13575 -1;13948 -1;10286 -1;13475 -1;14664 -1;14846 -1;11213 -1;13980 -1;14864 -1;15096 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02698 B09792.49;08331 B09792.50;09944 B09792.51;10042 B09792.52;13117 B09792.53;10352 B09792.101;11186 B09792.55;13575 B09792.56;13948 B09792.57;10286 B09792.102;13475 B09792.106;11213 B09792.60;13980 B09792.61;14664 B09792.117;14846 B09792.63;14864 B09792.64;15096 B09792.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (647581) 67108864, degreeTerms% "02697 1;02712 -1;05576 -1;09944 -1;07804 -1;11186 -1;07673 -1;13117 -1;10573 -1;13948 -1;09640 -1;13475 -1;12909 -1;14846 -1;10650 -1;13980 -1;13763 -1;15096 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02712 B09792.49;05576 B09792.66;07673 B09792.67;07804 B09792.68;10573 B09792.69;09640 B09792.108;10650 B09792.71;12909 B09792.72;13763 B09792.73;09944 B09792.51;13117 B09792.53;11186 B09792.55;13948 B09792.57;13475 B09792.106;13980 B09792.61;14846 B09792.63;15096 B09792.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2059) 4194304, degreeTerms% "02697 1;02703 -1;06287 -1;10352 -1;07804 -1;11186 -1;09721 -1;13575 -1;10573 -1;13948 -1;12523 -1;14664 -1;12909 -1;14846 -1;12973 -1;14864 -1;13763 -1;15096 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02703 B09792.49;06287 B09792.74;07804 B09792.68;09721 B09792.75;10573 B09792.69;12523 B09792.118;12909 B09792.72;12973 B09792.77;13763 B09792.73;10352 B09792.101;11186 B09792.55;13575 B09792.56;13948 B09792.57;14664 B09792.117;14846 B09792.63;14864 B09792.64;15096 B09792.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (673265) 67108864, degreeTerms% "02697 1;02707 -1;05660 -1;10042 -1;07673 -1;13117 -1;09721 -1;13575 -1;10573 -1;13948 -1;07831 -1;11213 -1;10650 -1;13980 -1;12973 -1;14864 -1;13763 -1;15096 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02707 B09792.49;05660 B09792.78;07673 B09792.67;09721 B09792.75;10573 B09792.69;07831 B09792.79;10650 B09792.71;12973 B09792.77;13763 B09792.73;10042 B09792.52;13117 B09792.53;13575 B09792.56;13948 B09792.57;11213 B09792.60;13980 B09792.61;14864 B09792.64;15096 B09792.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5318867) 67108864, degreeTerms% "02697 1;02700 -1;06217 -1;10286 -1;09640 -1;13475 -1;12523 -1;14664 -1;12909 -1;14846 -1;07831 -1;11213 -1;10650 -1;13980 -1;12973 -1;14864 -1;13763 -1;15096 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02700 B09792.49;06217 B09792.80;09640 B09792.108;07831 B09792.79;10650 B09792.71;12523 B09792.118;12909 B09792.72;12973 B09792.77;13763 B09792.73;10286 B09792.102;13475 B09792.106;11213 B09792.60;13980 B09792.61;14664 B09792.117;14846 B09792.63;14864 B09792.64;15096 B09792.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2110619) 67108864, degreeTerms% "08325 1;08331 -1;17696 -1;19091 -1;19136 -1;20852 -1;19096 -1;26056 -1;26205 -1;30357 -1;19129 -1;26196 -1;26304 -1;30567 -1;20855 -1;30361 -1;30580 -1;36861 -1;32072 -1;32239 -1;32609 -1;33194 -1;32245 -1;37035 -1;37090 -1;37201 -1;32598 -1;37086 -1;37246 -1;37390 -1;33207 -1;37203 -1;37392 -1;37493 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08331 B09792.81;17696 B09792.82;19091 B09792.83;19136 B09792.2;20852 B09792.4;19096 B09792.84;26056 B09792.85;26205 B09792.6;30357 B09792.8;19129 B09792.86;26196 B09792.87;26304 B09792.88;30567 B09792.12;20855 B09792.89;30361 B09792.90;30580 B09792.14;36861 B09792.16;32072 B09792.34;32239 B09792.36;32609 B09792.18;33194 B09792.20;32245 B09792.38;37035 B09792.40;37090 B09792.115;37201 B09792.24;32598 B09792.42;37086 B09792.91;37246 B09792.109;37390 B09792.28;33207 B09792.46;37203 B09792.48;37392 B09792.30;37493 B09792.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (66245) 33554432, degreeTerms% "08325 1;08330 -1;18103 -1;19091 -1;20049 -1;20852 -1;24667 -1;26056 -1;28165 -1;30357 -1;25763 -1;26196 -1;30441 -1;30567 -1;28171 -1;30361 -1;36815 -1;36861 -1;27624 -1;32239 -1;29729 -1;33194 -1;34915 -1;37035 -1;37117 -1;37201 -1;37044 -1;37086 -1;37312 -1;37390 -1;37122 -1;37203 -1;37438 -1;37493 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08330 B09792.81;18103 B09792.92;19091 B09792.83;20049 B09792.3;20852 B09792.4;24667 B09792.93;26056 B09792.85;28165 B09792.7;30357 B09792.8;25763 B09792.94;26196 B09792.87;30441 B09792.11;30567 B09792.12;28171 B09792.95;30361 B09792.90;36815 B09792.15;36861 B09792.16;27624 B09792.35;32239 B09792.36;29729 B09792.19;33194 B09792.20;34915 B09792.39;37035 B09792.40;37117 B09792.23;37201 B09792.24;37044 B09792.96;37086 B09792.91;37312 B09792.27;37390 B09792.28;37122 B09792.47;37203 B09792.48;37438 B09792.31;37493 B09792.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (537857) 67108864, degreeTerms% "08325 1;08329 -1;18445 -1;19136 -1;20049 -1;20852 -1;25772 -1;26205 -1;28165 -1;30357 -1;25853 -1;26304 -1;30441 -1;30567 -1;30451 -1;30580 -1;36815 -1;36861 -1;28453 -1;32609 -1;29729 -1;33194 -1;37052 -1;37090 -1;37117 -1;37201 -1;37221 -1;37246 -1;37312 -1;37390 -1;37314 -1;37392 -1;37438 -1;37493 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08329 B09792.81;18445 B09792.1;19136 B09792.2;20049 B09792.3;20852 B09792.4;25772 B09792.5;26205 B09792.6;28165 B09792.7;30357 B09792.8;25853 B09792.97;26304 B09792.88;30441 B09792.11;30567 B09792.12;30451 B09792.13;30580 B09792.14;36815 B09792.15;36861 B09792.16;28453 B09792.17;32609 B09792.18;29729 B09792.19;33194 B09792.20;37052 B09792.116;37090 B09792.115;37117 B09792.23;37201 B09792.24;37221 B09792.110;37246 B09792.109;37312 B09792.27;37390 B09792.28;37314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-215911) 67108864, degreeTerms% "08325 1;08328 -1;18117 -1;19096 -1;24667 -1;26056 -1;25772 -1;26205 -1;28165 -1;30357 -1;20054 -1;20855 -1;28171 -1;30361 -1;30451 -1;30580 -1;36815 -1;36861 -1;27627 -1;32245 -1;34915 -1;37035 -1;37052 -1;37090 -1;37117 -1;37201 -1;29740 -1;33207 -1;37122 -1;37203 -1;37314 -1;37392 -1;37438 -1;37493 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08328 B09792.81;18117 B09792.98;19096 B09792.84;24667 B09792.93;26056 B09792.85;25772 B09792.5;26205 B09792.6;28165 B09792.7;30357 B09792.8;20054 B09792.99;20855 B09792.89;28171 B09792.95;30361 B09792.90;30451 B09792.13;30580 B09792.14;36815 B09792.15;36861 B09792.16;27627 B09792.111;32245 B09792.38;34915 B09792.39;37035 B09792.40;37052 B09792.116;37090 B09792.115;37117 B09792.23;37201 B09792.24;29740 B09792.45;33207 B09792.46;37122 B09792.47;37203 B09792.48;37314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1284159) 33554432, degreeTerms% "08325 1;08327 -1;18432 -1;19129 -1;25763 -1;26196 -1;25853 -1;26304 -1;30441 -1;30567 -1;20054 -1;20855 -1;28171 -1;30361 -1;30451 -1;30580 -1;36815 -1;36861 -1;28435 -1;32598 -1;37044 -1;37086 -1;37221 -1;37246 -1;37312 -1;37390 -1;29740 -1;33207 -1;37122 -1;37203 -1;37314 -1;37392 -1;37438 -1;37493 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08327 B09792.81;18432 B09792.100;19129 B09792.86;25763 B09792.94;26196 B09792.87;25853 B09792.97;26304 B09792.88;30441 B09792.11;30567 B09792.12;20054 B09792.99;20855 B09792.89;28171 B09792.95;30361 B09792.90;30451 B09792.13;30580 B09792.14;36815 B09792.15;36861 B09792.16;28435 B09792.41;32598 B09792.42;37044 B09792.96;37086 B09792.91;37221 B09792.110;37246 B09792.109;37312 B09792.27;37390 B09792.28;29740 B09792.45;33207 B09792.46;37122 B09792.47;37203 B09792.48;37314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3495455) 67108864, degreeTerms% "08325 1;08326 -1;25977 -1;32072 -1;27624 -1;32239 -1;28453 -1;32609 -1;29729 -1;33194 -1;27627 -1;32245 -1;34915 -1;37035 -1;37052 -1;37090 -1;37117 -1;37201 -1;28435 -1;32598 -1;37044 -1;37086 -1;37221 -1;37246 -1;37312 -1;37390 -1;29740 -1;33207 -1;37122 -1;37203 -1;37314 -1;37392 -1;37438 -1;37493 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08326 B09792.81;25977 B09792.33;32072 B09792.34;27624 B09792.35;32239 B09792.36;28453 B09792.17;32609 B09792.18;29729 B09792.19;33194 B09792.20;27627 B09792.111;32245 B09792.38;34915 B09792.39;37035 B09792.40;37052 B09792.116;37090 B09792.115;37117 B09792.23;37201 B09792.24;28435 B09792.41;32598 B09792.42;37044 B09792.96;37086 B09792.91;37221 B09792.110;37246 B09792.109;37312 B09792.27;37390 B09792.28;29740 B09792.45;33207 B09792.46;37122 B09792.47;37203 B09792.48;37314 B09792.29;37392 B09792.30;37438 B09792.31;37493 B09792.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1153091) 67108864, degreeTerms% "02773 1;02774 -1;08336 -1;10049 -2;10312 -2;11233 -2;13129 -1;13569 -2;14008 -2;14653 -1;14871 -2;15122 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02774 B09792.49;08336 B09792.50;10049 B09792.51;10049 B09792.52;13129 B09792.53;10312 B09792.101;11233 B09792.55;13569 B09792.112;14008 B09792.57;10312 B09792.102;13569 B09792.106;11233 B09792.60;14008 B09792.61;14653 B09792.119;14871 B09792.63;14871 B09792.64;15122 B09792.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-267739) 67108864, degreeTerms% "02773 1;02780 -1;05681 -1;10049 -1;07844 -1;11233 -1;07708 -1;13129 -1;10720 -2;14008 -2;09708 -1;13569 -1;13005 -1;14871 -1;13822 -1;15122 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02780 B09792.103;05681 B09792.66;07708 B09792.67;07844 B09792.68;10720 B09792.69;09708 B09792.108;10720 B09792.71;13005 B09792.72;13822 B09792.73;10049 B09792.51;13129 B09792.53;11233 B09792.55;14008 B09792.57;13569 B09792.106;14008 B09792.61;14871 B09792.63;15122 B09792.65"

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

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-230383) 67108864, degreeTerms% "02773 1;02776 -1;06259 -1;10312 -1;07844 -1;11233 -1;09708 -1;13569 -1;10720 -1;14008 -1;12518 -1;14653 -1;13005 -2;14871 -2;13822 -1;15122 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02776 B09792.103;06259 B09792.74;07844 B09792.68;09708 B09792.114;10720 B09792.69;12518 B09792.120;13005 B09792.72;13005 B09792.77;13822 B09792.73;10312 B09792.101;11233 B09792.55;13569 B09792.112;14008 B09792.57;14653 B09792.119;14871 B09792.63;14871 B09792.64;15122 B09792.65"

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
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-267739) 67108864, degreeTerms% "02773 1;02780 -1;05681 -1;10049 -1;07708 -1;13129 -1;09708 -1;13569 -1;10720 -2;14008 -2;07844 -1;11233 -1;13005 -1;14871 -1;13822 -1;15122 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02780 B09792.103;05681 B09792.66;07708 B09792.67;07844 B09792.68;10720 B09792.69;09708 B09792.108;10720 B09792.71;13005 B09792.72;13822 B09792.73;10049 B09792.51;13129 B09792.53;11233 B09792.55;14008 B09792.57;13569 B09792.106;14008 B09792.61;14871 B09792.63;15122 B09792.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-230383) 67108864, degreeTerms% "02773 1;02776 -1;06259 -1;10312 -1;09708 -1;13569 -1;12518 -1;14653 -1;13005 -2;14871 -2;07844 -1;11233 -1;10720 -1;14008 -1;13822 -1;15122 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02776 B09792.103;06259 B09792.74;07844 B09792.68;09708 B09792.114;10720 B09792.69;12518 B09792.120;13005 B09792.72;13005 B09792.77;13822 B09792.73;10312 B09792.101;11233 B09792.55;13569 B09792.112;14008 B09792.57;14653 B09792.119;14871 B09792.63;14871 B09792.64;15122 B09792.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (196157) 8388608, degreeTerms% "08332 1;08336 -1;17697 -1;19097 -2;19133 -2;20856 -2;26060 -1;26201 -2;30363 -2;26303 -1;30579 -2;36862 -1;32075 -1;32250 -2;32606 -2;33212 -2;37036 -1;37089 -2;37204 -2;37245 -1;37393 -2;37494 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08336 B09792.0;17697 B09792.82;19097 B09792.83;19133 B09792.2;20856 B09792.4;19097 B09792.84;26060 B09792.85;26201 B09792.6;30363 B09792.8;19133 B09792.86;26201 B09792.87;26303 B09792.10;30579 B09792.12;20856 B09792.89;30363 B09792.90;30579 B09792.14;36862 B09792.16;32075 B09792.34;32250 B09792.36;32606 B09792.18;33212 B09792.20;32250 B09792.38;37036 B09792.40;37089 B09792.115;37204 B09792.24;32606 B09792.42;37089 B09792.91;37245 B09792.104;37393 B09792.28;33212 B09792.46;37204 B09792.48;37393 B09792.30;37494 B09792.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1380099) 67108864, degreeTerms% "08332 1;08335 -1;18118 -1;19097 -1;20057 -1;20856 -1;24674 -1;26060 -1;28180 -2;30363 -2;25768 -1;26201 -1;30449 -1;30579 -1;36816 -1;36862 -1;27631 -1;32250 -1;29744 -1;33212 -1;34926 -1;37036 -1;37125 -2;37204 -2;37051 -1;37089 -1;37315 -1;37393 -1;37439 -1;37494 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08335 B09792.0;18118 B09792.92;19097 B09792.83;20057 B09792.3;20856 B09792.4;24674 B09792.93;26060 B09792.85;28180 B09792.7;30363 B09792.8;25768 B09792.94;26201 B09792.87;30449 B09792.11;30579 B09792.12;28180 B09792.95;30363 B09792.90;36816 B09792.15;36862 B09792.16;27631 B09792.121;32250 B09792.36;29744 B09792.19;33212 B09792.20;34926 B09792.39;37036 B09792.40;37125 B09792.23;37204 B09792.24;37051 B09792.96;37089 B09792.91;37315 B09792.27;37393 B09792.28;37125 B09792.47;37204 B09792.48;37439 B09792.31;37494 B09792.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows09840
end

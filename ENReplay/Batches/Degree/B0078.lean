module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-544689) 33554432, degreeTerms% "00451 1;00457 -1;01170 -1;02209 -1;02724 -1;03266 -1;01664 -1;02395 -1;03059 -1;03512 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00457 P001.0481;01170 P001.0531;01664 P001.0524;02209 P001.0532;02395 P001.0526;02724 P001.0533;03059 P001.0528;03266 P001.0534;03512 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-938701) 67108864, degreeTerms% "02015 1;02017 -1;05114 -1;06366 -1;07194 -1;08905 -1;08600 -1;09145 -1;12010 -1;12134 -1;09580 -1;12572 -1;10014 -1;12740 -1;12828 -1;13026 -1;13137 -1;13385 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02017 P002.0921;05114 P002.0956;06366 P002.0926;07194 P002.0940;08905 P002.0927;08600 P002.0948;09145 P002.0928;12010 P002.0941;12134 P002.0929;09580 P003.0962;12572 P003.0964;10014 P002.0944;12740 P002.0935;12828 P003.0961;13026 P002.0936;13137 P002.0959;13385 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-133437) 16777216, degreeTerms% "02015 1;02025 -1;04557 -1;06366 -1;06204 -1;08905 -1;06364 -1;09145 -1;08903 -1;12134 -1;12328 -1;12572 -1;12408 -1;12740 -1;12567 -1;13026 -1;12736 -1;13385 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02025 P002.0921;04557 P002.0922;06204 P002.0923;06364 P002.0924;08903 P002.0925;06366 P002.0926;08905 P002.0927;09145 P002.0928;12134 P002.0929;12328 P002.0955;12408 P002.0931;12567 P003.0963;12736 P002.0933;12572 P003.0964;12740 P002.0935;13026 P002.0936;13385 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-744351) 67108864, degreeTerms% "02015 1;02021 -1;04849 -1;07194 -1;06204 -1;08905 -1;07191 -1;12010 -1;08903 -1;12134 -1;07294 -1;10014 -1;12408 -1;12740 -1;10010 -1;13137 -1;12736 -1;13385 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02021 P002.0921;04849 P002.0938;06204 P002.0923;07191 P002.0939;08903 P002.0925;07194 P002.0940;08905 P002.0927;12010 P002.0941;12134 P002.0929;07294 P002.0942;12408 P002.0931;10010 P002.0943;12736 P002.0933;10014 P002.0944;12740 P002.0935;13137 P002.0959;13385 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (65817) 33554432, degreeTerms% "02015 1;02018 -1;05111 -1;08600 -1;06364 -1;09145 -1;07191 -1;12010 -1;08903 -1;12134 -1;09575 -1;12828 -1;12567 -1;13026 -1;10010 -1;13137 -1;12736 -1;13385 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02018 P002.0921;05111 P002.0947;06364 P002.0924;07191 P002.0939;08903 P002.0925;08600 P002.0948;09145 P002.0928;12010 P002.0941;12134 P002.0929;09575 P003.0960;12567 P003.0963;10010 P002.0943;12736 P002.0933;12828 P003.0961;13026 P002.0936;13137 P002.0959;13385 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2467) 524288, degreeTerms% "02015 1;02016 -1;06066 -1;09580 -1;12328 -1;12572 -1;07294 -1;10014 -1;12408 -1;12740 -1;09575 -1;12828 -1;12567 -1;13026 -1;10010 -1;13137 -1;12736 -1;13385 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02016 P002.0921;06066 P002.0951;12328 P002.0955;07294 P002.0942;12408 P002.0931;09575 P003.0960;12567 P003.0963;10010 P002.0943;12736 P002.0933;09580 P003.0962;12572 P003.0964;10014 P002.0944;12740 P002.0935;12828 P003.0961;13026 P002.0936;13137 P002.0959;13385 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-441875) 16777216, degreeTerms% "00273 1;00292 -1;00880 -1;01530 -1;01449 -1;02279 -1;02421 -1;02930 -1;02786 -1;03338 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00292 P001.0481;00880 P001.0523;01449 P002.0684;01530 P001.0525;02279 P002.0685;02421 P001.0527;02786 P001.0528;02930 P001.0529;03338 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-880619) 67108864, degreeTerms% "00273 1;00276 -1;01172 -1;01530 -1;02034 -1;02279 -1;02727 -1;02930 -1;03092 -1;03338 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00276 P001.0481;01172 P001.0535;01530 P001.0525;02034 P001.0532;02279 P002.0685;02727 P001.0536;02930 P001.0529;03092 P001.0534;03338 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (297797) 16777216, degreeTerms% "00273 1;00282 -1;01111 -1;01449 -1;02034 -1;02279 -1;02553 -1;02786 -1;03092 -1;03338 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00282 P001.0481;01111 P001.0572;01449 P002.0684;02034 P001.0532;02279 P002.0685;02553 P001.0573;02786 P001.0528;03092 P001.0534;03338 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (301697) 67108864, degreeTerms% "00273 1;00274 -1;01957 -1;02421 -1;02727 -1;02930 -1;02553 -1;02786 -1;03092 -1;03338 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00274 P001.0481;01957 P001.0537;02421 P001.0527;02553 P001.0573;02786 P001.0528;02727 P001.0536;02930 P001.0529;03092 P001.0534;03338 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-652027) 67108864, degreeTerms% "01165 1;01179 -1;04000 -1;05585 -1;04274 -1;06511 -1;05264 -1;08394 -1;05907 -1;08972 -1;06190 -1;09669 -1;06635 -1;10250 -1;08839 -1;10658 -1;09049 -1;10893 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01179 P002.0680;04000 P002.0652;04274 P002.0653;05264 P002.0654;05907 P002.0655;05585 P002.0656;06511 P002.0657;08394 P002.0658;08972 P002.0659;06190 P002.0660;06635 P002.0661;08839 P002.0662;09049 P002.0663;09669 P002.0686;10250 P002.0687;10658 P002.0666;10893 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (25641) 8388608, degreeTerms% "01165 1;01167 -1;05113 -1;05585 -1;06109 -1;06511 -1;08231 -1;08394 -1;08714 -1;08972 -1;09577 -1;09669 -1;09734 -1;10250 -1;10375 -1;10658 -1;10706 -1;10893 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01167 P002.0680;05113 P002.0676;05585 P002.0656;06109 R002.0918;06511 P002.0657;08231 P002.0689;08394 P002.0658;08714 P002.0671;08972 P002.0659;09577 P002.0678;09669 P002.0686;09734 P002.0679;10250 P002.0687;10375 P002.0674;10658 P002.0666;10706 P002.0675;10893 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-57911) 16777216, degreeTerms% "01165 1;01174 -1;04051 -1;04274 -1;06109 -1;06511 -1;05368 -1;05907 -1;08714 -1;08972 -1;05666 -1;06635 -1;09734 -1;10250 -1;08439 -1;09049 -1;10706 -1;10893 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01174 P002.0680;04051 R002.0919;04274 P002.0653;05368 P002.0669;05907 P002.0655;06109 R002.0918;06511 P002.0657;08714 P002.0671;08972 P002.0659;05666 P002.0682;06635 P002.0661;08439 P002.0673;09049 P002.0663;09734 P002.0679;10250 P002.0687;10706 P002.0675;10893 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-203983) 16777216, degreeTerms% "01165 1;01170 -1;04906 -1;05264 -1;08231 -1;08394 -1;05368 -1;05907 -1;08714 -1;08972 -1;08297 -1;08839 -1;10375 -1;10658 -1;08439 -1;09049 -1;10706 -1;10893 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01170 P002.0680;04906 P002.0688;05264 P002.0654;05368 P002.0669;05907 P002.0655;08231 P002.0689;08394 P002.0658;08714 P002.0671;08972 P002.0659;08297 P002.0672;08839 P002.0662;08439 P002.0673;09049 P002.0663;10375 P002.0674;10658 P002.0666;10706 P002.0675;10893 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (64395) 8388608, degreeTerms% "01165 1;01166 -1;05207 -1;06190 -1;09577 -1;09669 -1;05666 -1;06635 -1;09734 -1;10250 -1;08297 -1;08839 -1;10375 -1;10658 -1;08439 -1;09049 -1;10706 -1;10893 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01166 P002.0680;05207 P002.0683;06190 P002.0660;05666 P002.0682;06635 P002.0661;08297 P002.0672;08839 P002.0662;08439 P002.0673;09049 P002.0663;09577 P002.0678;09669 P002.0686;09734 P002.0679;10250 P002.0687;10375 P002.0674;10658 P002.0666;10706 P002.0675;10893 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (68625) 16777216, degreeTerms% "05108 1;05114 -1;16288 -1;16941 -1;17038 -1;18529 -1;18119 -1;18859 -1;21965 -1;22588 -1;18231 -1;22198 -1;19070 -1;22773 -1;25677 -1;25884 -1;26037 -1;26794 -1;24169 -1;24231 -1;24735 -1;26450 -1;26521 -1;26631 -1;28117 -1;28241 -1;27428 -1;28296 -1;27736 -1;28418 -1;28518 -1;28639 -1;28760 -1;28904 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05114 R002.0854;16288 R002.0855;16941 R002.0856;17038 R002.0857;18529 R002.0858;18119 R002.0859;18859 R002.0860;21965 R002.0861;22588 R002.0862;18231 R002.0863;22198 R002.0864;19070 R002.0865;22773 R002.0866;25677 R002.0867;25884 R002.0868;26037 R002.0869;26794 R002.0870;24169 R002.0871;24231 R002.0923;24735 R002.0873;26450 R002.0924;26521 R002.0875;26631 R002.0876;28117 R002.0877;28241 R002.0878;27428 R002.0925;28296 R002.0880;27736 R002.0926;28418 R002.0882;28518 R002.0883;28639 R002.0884;28760 R002.0885;28904 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows04992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-917033) 67108864, degreeTerms% "05108 1;05113 -1;16431 -1;16941 -1;18394 -1;18529 -1;18452 -1;18859 -1;22531 -1;22588 -1;22057 -1;22198 -1;22685 -1;22773 -1;25838 -1;25884 -1;26728 -1;26794 -1;22178 -1;24231 -1;25773 -1;26450 -1;26085 -1;26631 -1;28175 -1;28241 -1;28265 -1;28296 -1;28352 -1;28418 -1;28573 -1;28639 -1;28826 -1;28904 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05113 R002.0854;16431 R002.0887;16941 R002.0856;18394 R002.0888;18529 R002.0858;18452 R002.0889;18859 R002.0860;22531 R002.0890;22588 R002.0862;22057 R002.0891;22198 R002.0864;22685 R002.0892;22773 R002.0866;25838 R002.0920;25884 R002.0868;26728 R002.0894;26794 R002.0870;22178 R002.0895;24231 R002.0923;25773 R002.0896;26450 R002.0924;26085 R002.0897;26631 R002.0876;28175 R002.0898;28241 R002.0878;28265 R002.0899;28296 R002.0880;28352 R002.0900;28418 R002.0882;28573 R002.0901;28639 R002.0884;28826 R002.0902;28904 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (4393) 8388608, degreeTerms% "05108 1;05112 -1;16716 -1;17038 -1;18394 -1;18529 -1;21830 -1;21965 -1;22531 -1;22588 -1;18944 -1;19070 -1;22685 -1;22773 -1;25991 -1;26037 -1;26728 -1;26794 -1;24510 -1;24735 -1;25773 -1;26450 -1;28083 -1;28117 -1;28175 -1;28241 -1;27500 -1;27736 -1;28352 -1;28418 -1;28694 -1;28760 -1;28826 -1;28904 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05112 R002.0854;16716 R002.0903;17038 R002.0857;18394 R002.0888;18529 R002.0858;21830 R002.0904;21965 R002.0861;22531 R002.0890;22588 R002.0862;18944 R002.0905;19070 R002.0865;22685 R002.0892;22773 R002.0866;25991 R002.0906;26037 R002.0869;26728 R002.0894;26794 R002.0870;24510 R002.0907;24735 R002.0873;25773 R002.0896;26450 R002.0924;28083 R002.0908;28117 R002.0877;28175 R002.0898;28241 R002.0878;27500 R002.0909;27736 R002.0926;28352 R002.0900;28418 R002.0882;28694 R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-158469) 33554432, degreeTerms% "05108 1;05111 -1;17924 -1;18119 -1;18452 -1;18859 -1;21830 -1;21965 -1;22531 -1;22588 -1;25620 -1;25677 -1;25838 -1;25884 -1;25991 -1;26037 -1;26728 -1;26794 -1;25969 -1;26521 -1;26085 -1;26631 -1;28083 -1;28117 -1;28175 -1;28241 -1;28463 -1;28518 -1;28573 -1;28639 -1;28694 -1;28760 -1;28826 -1;28904 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05111 R002.0854;17924 R002.0911;18119 R002.0859;18452 R002.0889;18859 R002.0860;21830 R002.0904;21965 R002.0861;22531 R002.0890;22588 R002.0862;25620 R002.0927;25677 R002.0867;25838 R002.0920;25884 R002.0868;25991 R002.0906;26037 R002.0869;26728 R002.0894;26794 R002.0870;25969 R002.0913;26521 R002.0875;26085 R002.0897;26631 R002.0876;28083 R002.0908;28117 R002.0877;28175 R002.0898;28241 R002.0878;28463 R002.0914;28518 R002.0883;28573 R002.0901;28639 R002.0884;28694 R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (281759) 67108864, degreeTerms% "05108 1;05110 -1;17998 -1;18231 -1;22057 -1;22198 -1;18944 -1;19070 -1;22685 -1;22773 -1;25620 -1;25677 -1;25838 -1;25884 -1;25991 -1;26037 -1;26728 -1;26794 -1;27410 -1;27428 -1;28265 -1;28296 -1;27500 -1;27736 -1;28352 -1;28418 -1;28463 -1;28518 -1;28573 -1;28639 -1;28694 -1;28760 -1;28826 -1;28904 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05110 R002.0854;17998 R002.0915;18231 R002.0863;22057 R002.0891;22198 R002.0864;18944 R002.0905;19070 R002.0865;22685 R002.0892;22773 R002.0866;25620 R002.0927;25677 R002.0867;25838 R002.0920;25884 R002.0868;25991 R002.0906;26037 R002.0869;26728 R002.0894;26794 R002.0870;27410 R002.0916;27428 R002.0925;28265 R002.0899;28296 R002.0880;27500 R002.0909;27736 R002.0926;28352 R002.0900;28418 R002.0882;28463 R002.0914;28518 R002.0883;28573 R002.0901;28639 R002.0884;28694 R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (3977) 2097152, degreeTerms% "05108 1;05109 -1;21799 -1;24169 -1;22178 -1;24231 -1;24510 -1;24735 -1;25773 -1;26450 -1;25969 -1;26521 -1;26085 -1;26631 -1;28083 -1;28117 -1;28175 -1;28241 -1;27410 -1;27428 -1;28265 -1;28296 -1;27500 -1;27736 -1;28352 -1;28418 -1;28463 -1;28518 -1;28573 -1;28639 -1;28694 -1;28760 -1;28826 -1;28904 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05109 R002.0854;21799 R002.0917;24169 R002.0871;22178 R002.0895;24231 R002.0923;24510 R002.0907;24735 R002.0873;25773 R002.0896;26450 R002.0924;25969 R002.0913;26521 R002.0875;26085 R002.0897;26631 R002.0876;28083 R002.0908;28117 R002.0877;28175 R002.0898;28241 R002.0878;27410 R002.0916;27428 R002.0925;28265 R002.0899;28296 R002.0880;27500 R002.0909;27736 R002.0926;28352 R002.0900;28418 R002.0882;28463 R002.0914;28518 R002.0883;28573 R002.0901;28639 R002.0884;28694 R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1309631) 67108864, degreeTerms% "00332 1;00351 -1;00910 -1;01567 -1;01486 -1;02311 -1;02437 -1;02949 -1;02820 -1;03375 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00351 P001.0481;00910 P001.0523;01486 P002.0684;01567 P001.0525;02311 P002.0685;02437 P001.0527;02820 P001.0528;02949 P001.0529;03375 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4125309) 33554432, degreeTerms% "00332 1;00335 -1;01193 -1;01567 -1;02071 -1;02311 -1;02651 -1;02949 -1;03129 -1;03375 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00335 P001.0481;01193 P001.0535;01567 P001.0525;02071 P001.0532;02311 P002.0685;02651 P001.0536;02949 P001.0529;03129 P001.0534;03375 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-778217) 33554432, degreeTerms% "00332 1;00341 -1;01147 -1;01486 -1;02071 -1;02311 -1;02566 -1;02820 -1;03129 -1;03375 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00341 P001.0481;01147 P001.0572;01486 P002.0684;02071 P001.0532;02311 P002.0685;02566 P001.0573;02820 P001.0528;03129 P001.0534;03375 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-150943) 4194304, degreeTerms% "00332 1;00333 -1;01867 -1;02437 -1;02651 -1;02949 -1;02566 -1;02820 -1;03129 -1;03375 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00333 P001.0481;01867 P001.0537;02437 P001.0527;02566 P001.0573;02820 P001.0528;02651 P001.0536;02949 P001.0529;03129 P001.0534;03375 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-451621) 67108864, degreeTerms% "01186 1;01200 -1;04007 -1;05592 -1;04287 -1;06518 -1;05278 -1;08400 -1;05920 -1;08978 -1;06176 -1;09675 -1;06621 -1;10256 -1;08846 -1;10665 -1;09056 -1;10900 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01200 P002.0680;04007 P002.0652;04287 P002.0653;05278 P002.0654;05920 P002.0655;05592 P002.0656;06518 P002.0657;08400 P002.0658;08978 P002.0659;06176 P002.0660;06621 P002.0661;08846 P002.0662;09056 P002.0663;09675 P002.0664;10256 P002.0665;10665 P002.0666;10900 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3074907) 67108864, degreeTerms% "01186 1;01188 -1;05120 -1;05592 -1;06115 -1;06518 -1;08243 -1;08400 -1;08721 -1;08978 -1;09544 -1;09675 -1;09715 -1;10256 -1;10382 -1;10665 -1;10713 -1;10900 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01188 P002.0680;05120 P002.0676;05592 P002.0656;06115 R002.0918;06518 P002.0657;08243 P002.0689;08400 P002.0658;08721 P002.0671;08978 P002.0659;09544 P002.0678;09675 P002.0664;09715 P002.0679;10256 P002.0665;10382 P002.0674;10665 P002.0666;10713 P002.0675;10900 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3491057) 67108864, degreeTerms% "01186 1;01195 -1;04057 -1;04287 -1;06115 -1;06518 -1;05375 -1;05920 -1;08721 -1;08978 -1;05652 -1;06621 -1;09715 -1;10256 -1;08446 -1;09056 -1;10713 -1;10900 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01195 P002.0680;04057 R002.0919;04287 P002.0653;05375 P002.0669;05920 P002.0655;06115 R002.0918;06518 P002.0657;08721 P002.0671;08978 P002.0659;05652 P002.0682;06621 P002.0661;08446 P002.0673;09056 P002.0663;09715 P002.0679;10256 P002.0665;10713 P002.0675;10900 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1062451) 33554432, degreeTerms% "01186 1;01191 -1;04917 -1;05278 -1;08243 -1;08400 -1;05375 -1;05920 -1;08721 -1;08978 -1;08302 -1;08846 -1;10382 -1;10665 -1;08446 -1;09056 -1;10713 -1;10900 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01191 P002.0680;04917 P002.0688;05278 P002.0654;05375 P002.0669;05920 P002.0655;08243 P002.0689;08400 P002.0658;08721 P002.0671;08978 P002.0659;08302 P002.0672;08846 P002.0662;08446 P002.0673;09056 P002.0663;10382 P002.0674;10665 P002.0666;10713 P002.0675;10900 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1627965) 67108864, degreeTerms% "01186 1;01187 -1;05186 -1;06176 -1;09544 -1;09675 -1;05652 -1;06621 -1;09715 -1;10256 -1;08302 -1;08846 -1;10382 -1;10665 -1;08446 -1;09056 -1;10713 -1;10900 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01187 P002.0680;05186 P002.0683;06176 P002.0660;05652 P002.0682;06621 P002.0661;08302 P002.0672;08846 P002.0662;08446 P002.0673;09056 P002.0663;09544 P002.0678;09675 P002.0664;09715 P002.0679;10256 P002.0665;10382 P002.0674;10665 P002.0666;10713 P002.0675;10900 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2379259) 33554432, degreeTerms% "05115 1;05121 -1;16289 -1;16943 -1;17040 -1;18530 -1;18122 -1;18861 -1;21967 -1;22589 -1;18232 -1;22199 -1;19071 -1;22774 -1;25678 -1;25885 -1;26038 -1;26795 -1;24166 -1;24232 -1;24729 -1;26451 -1;26523 -1;26633 -1;28118 -1;28242 -1;27429 -1;28297 -1;27737 -1;28419 -1;28519 -1;28640 -1;28761 -1;28905 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05121 R002.0854;16289 R002.0855;16943 R002.0856;17040 R002.0857;18530 R002.0858;18122 R002.0859;18861 R002.0860;21967 R002.0861;22589 R002.0862;18232 R002.0863;22199 R002.0864;19071 R002.0865;22774 R002.0866;25678 R002.0867;25885 R002.0868;26038 R002.0869;26795 R002.0870;24166 R002.0871;24232 R002.0872;24729 R002.0873;26451 R002.0874;26523 R002.0875;26633 R002.0876;28118 R002.0877;28242 R002.0878;27429 R002.0879;28297 R002.0880;27737 R002.0881;28419 R002.0882;28519 R002.0883;28640 R002.0884;28761 R002.0885;28905 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3828347) 67108864, degreeTerms% "05115 1;05120 -1;16432 -1;16943 -1;18395 -1;18530 -1;18454 -1;18861 -1;22532 -1;22589 -1;22058 -1;22199 -1;22686 -1;22774 -1;25840 -1;25885 -1;26729 -1;26795 -1;22169 -1;24232 -1;25769 -1;26451 -1;26086 -1;26633 -1;28176 -1;28242 -1;28266 -1;28297 -1;28353 -1;28419 -1;28574 -1;28640 -1;28827 -1;28905 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05120 R002.0854;16432 R002.0887;16943 R002.0856;18395 R002.0888;18530 R002.0858;18454 R002.0889;18861 R002.0860;22532 R002.0890;22589 R002.0862;22058 R002.0891;22199 R002.0864;22686 R002.0892;22774 R002.0866;25840 R002.0920;25885 R002.0868;26729 R002.0894;26795 R002.0870;22169 R002.0895;24232 R002.0872;25769 R002.0896;26451 R002.0874;26086 R002.0897;26633 R002.0876;28176 R002.0898;28242 R002.0878;28266 R002.0899;28297 R002.0880;28353 R002.0900;28419 R002.0882;28574 R002.0901;28640 R002.0884;28827 R002.0902;28905 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-359245) 33554432, degreeTerms% "05115 1;05119 -1;16717 -1;17040 -1;18395 -1;18530 -1;21831 -1;21967 -1;22532 -1;22589 -1;18945 -1;19071 -1;22686 -1;22774 -1;25992 -1;26038 -1;26729 -1;26795 -1;24507 -1;24729 -1;25769 -1;26451 -1;28084 -1;28118 -1;28176 -1;28242 -1;27496 -1;27737 -1;28353 -1;28419 -1;28695 -1;28761 -1;28827 -1;28905 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05119 R002.0854;16717 R002.0903;17040 R002.0857;18395 R002.0888;18530 R002.0858;21831 R002.0904;21967 R002.0861;22532 R002.0890;22589 R002.0862;18945 R002.0905;19071 R002.0865;22686 R002.0892;22774 R002.0866;25992 R002.0906;26038 R002.0869;26729 R002.0894;26795 R002.0870;24507 R002.0907;24729 R002.0873;25769 R002.0896;26451 R002.0874;28084 R002.0908;28118 R002.0877;28176 R002.0898;28242 R002.0878;27496 R002.0909;27737 R002.0881;28353 R002.0900;28419 R002.0882;28695 R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (82885) 4194304, degreeTerms% "05115 1;05118 -1;17926 -1;18122 -1;18454 -1;18861 -1;21831 -1;21967 -1;22532 -1;22589 -1;25622 -1;25678 -1;25840 -1;25885 -1;25992 -1;26038 -1;26729 -1;26795 -1;25970 -1;26523 -1;26086 -1;26633 -1;28084 -1;28118 -1;28176 -1;28242 -1;28464 -1;28519 -1;28574 -1;28640 -1;28695 -1;28761 -1;28827 -1;28905 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05118 R002.0854;17926 R002.0911;18122 R002.0859;18454 R002.0889;18861 R002.0860;21831 R002.0904;21967 R002.0861;22532 R002.0890;22589 R002.0862;25622 R002.0927;25678 R002.0867;25840 R002.0920;25885 R002.0868;25992 R002.0906;26038 R002.0869;26729 R002.0894;26795 R002.0870;25970 R002.0913;26523 R002.0875;26086 R002.0897;26633 R002.0876;28084 R002.0908;28118 R002.0877;28176 R002.0898;28242 R002.0878;28464 R002.0914;28519 R002.0883;28574 R002.0901;28640 R002.0884;28695 R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3244191) 67108864, degreeTerms% "05115 1;05117 -1;17999 -1;18232 -1;22058 -1;22199 -1;18945 -1;19071 -1;22686 -1;22774 -1;25622 -1;25678 -1;25840 -1;25885 -1;25992 -1;26038 -1;26729 -1;26795 -1;27404 -1;27429 -1;28266 -1;28297 -1;27496 -1;27737 -1;28353 -1;28419 -1;28464 -1;28519 -1;28574 -1;28640 -1;28695 -1;28761 -1;28827 -1;28905 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05117 R002.0854;17999 R002.0915;18232 R002.0863;22058 R002.0891;22199 R002.0864;18945 R002.0905;19071 R002.0865;22686 R002.0892;22774 R002.0866;25622 R002.0927;25678 R002.0867;25840 R002.0920;25885 R002.0868;25992 R002.0906;26038 R002.0869;26729 R002.0894;26795 R002.0870;27404 R002.0916;27429 R002.0879;28266 R002.0899;28297 R002.0880;27496 R002.0909;27737 R002.0881;28353 R002.0900;28419 R002.0882;28464 R002.0914;28519 R002.0883;28574 R002.0901;28640 R002.0884;28695 R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3436777) 67108864, degreeTerms% "05115 1;05116 -1;21791 -1;24166 -1;22169 -1;24232 -1;24507 -1;24729 -1;25769 -1;26451 -1;25970 -1;26523 -1;26086 -1;26633 -1;28084 -1;28118 -1;28176 -1;28242 -1;27404 -1;27429 -1;28266 -1;28297 -1;27496 -1;27737 -1;28353 -1;28419 -1;28464 -1;28519 -1;28574 -1;28640 -1;28695 -1;28761 -1;28827 -1;28905 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05116 R002.0854;21791 R002.0921;24166 R002.0871;22169 R002.0895;24232 R002.0872;24507 R002.0907;24729 R002.0873;25769 R002.0896;26451 R002.0874;25970 R002.0913;26523 R002.0875;26086 R002.0897;26633 R002.0876;28084 R002.0908;28118 R002.0877;28176 R002.0898;28242 R002.0878;27404 R002.0916;27429 R002.0879;28266 R002.0899;28297 R002.0880;27496 R002.0909;27737 R002.0881;28353 R002.0900;28419 R002.0882;28464 R002.0914;28519 R002.0883;28574 R002.0901;28640 R002.0884;28695 R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-535595) 16777216, degreeTerms% "00427 1;00430 -1;01234 -1;02687 -1;01647 -1;02991 -1;02172 -1;03250 -1;02379 -1;03496 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00430 P001.0481;01234 P001.0580;01647 P001.0525;02172 P001.0532;02379 P001.0526;02687 P001.0536;02991 P001.0570;03250 P001.0534;03496 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3449715) 67108864, degreeTerms% "00427 1;00428 -1;01898 -1;02687 -1;02486 -1;02991 -1;02679 -1;03250 -1;02983 -1;03496 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00428 P001.0481;01898 P001.0537;02486 P001.0577;02679 P001.0573;02983 P001.0528;02687 P001.0536;02991 P001.0570;03250 P001.0534;03496 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-767555) 16777216, degreeTerms% "00427 1;00439 -1;00977 -1;01647 -1;02486 -1;02991 -1;01643 -1;02379 -1;02983 -1;03496 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00439 P001.0481;00977 P001.0523;01643 P001.0524;01647 P001.0525;02379 P001.0526;02486 P001.0577;02983 P001.0528;02991 P001.0570;03496 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2589563) 67108864, degreeTerms% "00427 1;00433 -1;01225 -1;02172 -1;02679 -1;03250 -1;01643 -1;02379 -1;02983 -1;03496 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00433 P001.0481;01225 P001.0531;01643 P001.0524;02172 P001.0532;02379 P001.0526;02679 P001.0573;02983 P001.0528;03250 P001.0534;03496 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-366529) 16777216, degreeTerms% "01888 1;01890 -1;05128 -1;06240 -1;07147 -1;08709 -1;08554 -1;09109 -1;11962 -1;12058 -1;09558 -1;12564 -1;09930 -1;12694 -1;12814 -1;12981 -1;13123 -1;13340 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01890 P002.0921;05128 P002.0956;06240 P002.0926;07147 P002.0940;08709 P002.0927;08554 P002.0948;09109 P002.0928;11962 P002.0941;12058 P002.0929;09558 P002.0952;12564 P002.0934;09930 P002.0944;12694 P002.0935;12814 P002.0950;12981 P002.0936;13123 P002.0945;13340 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (171481) 16777216, degreeTerms% "01888 1;01898 -1;04511 -1;06240 -1;06103 -1;08709 -1;06238 -1;09109 -1;08707 -1;12058 -1;12323 -1;12564 -1;12384 -1;12694 -1;12560 -1;12981 -1;12690 -1;13340 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01898 P002.0921;04511 P002.0922;06103 P002.0923;06238 P002.0924;08707 P002.0925;06240 P002.0926;08709 P002.0927;09109 P002.0928;12058 P002.0929;12323 P002.0955;12384 P002.0931;12560 P002.0932;12690 P002.0933;12564 P002.0934;12694 P002.0935;12981 P002.0936;13340 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (265161) 16777216, degreeTerms% "01888 1;01894 -1;04779 -1;07147 -1;06103 -1;08709 -1;07144 -1;11962 -1;08707 -1;12058 -1;07272 -1;09930 -1;12384 -1;12694 -1;09926 -1;13123 -1;12690 -1;13340 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01894 P002.0921;04779 P002.0938;06103 P002.0923;07144 P002.0939;08707 P002.0925;07147 P002.0940;08709 P002.0927;11962 P002.0941;12058 P002.0929;07272 P002.0942;12384 P002.0931;09926 P002.0943;12690 P002.0933;09930 P002.0944;12694 P002.0935;13123 P002.0945;13340 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1655167) 33554432, degreeTerms% "01888 1;01891 -1;05125 -1;08554 -1;06238 -1;09109 -1;07144 -1;11962 -1;08707 -1;12058 -1;09554 -1;12814 -1;12560 -1;12981 -1;09926 -1;13123 -1;12690 -1;13340 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01891 P002.0921;05125 P002.0947;06238 P002.0924;07144 P002.0939;08707 P002.0925;08554 P002.0948;09109 P002.0928;11962 P002.0941;12058 P002.0929;09554 P002.0949;12560 P002.0932;09926 P002.0943;12690 P002.0933;12814 P002.0950;12981 P002.0936;13123 P002.0945;13340 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-83137) 16777216, degreeTerms% "01888 1;01889 -1;06060 -1;09558 -1;12323 -1;12564 -1;07272 -1;09930 -1;12384 -1;12694 -1;09554 -1;12814 -1;12560 -1;12981 -1;09926 -1;13123 -1;12690 -1;13340 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01889 P002.0921;06060 P002.0951;12323 P002.0955;07272 P002.0942;12384 P002.0931;09554 P002.0949;12560 P002.0932;09926 P002.0943;12690 P002.0933;09558 P002.0952;12564 P002.0934;09930 P002.0944;12694 P002.0935;12814 P002.0950;12981 P002.0936;13123 P002.0945;13340 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2383095) 67108864, degreeTerms% "01220 1;01234 -1;04019 -1;05599 -1;04303 -1;06532 -1;05292 -1;08413 -1;05936 -1;08997 -1;06151 -1;09695 -1;06572 -1;10266 -1;08776 -1;10679 -1;09015 -1;10912 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01234 P002.0680;04019 P002.0652;04303 P002.0653;05292 P002.0654;05936 P002.0655;05599 P002.0656;06532 P002.0657;08413 P002.0658;08997 P002.0659;06151 P002.0660;06572 P002.0661;08776 P002.0662;09015 P002.0663;09695 P002.0686;10266 P002.0693;10679 P002.0666;10912 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2287775) 67108864, degreeTerms% "01220 1;01222 -1;05127 -1;05599 -1;06122 -1;06532 -1;08264 -1;08413 -1;08742 -1;08997 -1;09555 -1;09695 -1;09687 -1;10266 -1;10394 -1;10679 -1;10692 -1;10912 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01222 P002.0680;05127 P002.0676;05599 P002.0656;06122 P002.0677;06532 P002.0657;08264 P002.0689;08413 P002.0658;08742 P002.0671;08997 P002.0659;09555 P002.0694;09695 P002.0686;09687 P002.0679;10266 P002.0693;10394 P002.0674;10679 P002.0666;10692 P002.0675;10912 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-537737) 67108864, degreeTerms% "01220 1;01229 -1;04038 -1;04303 -1;06122 -1;06532 -1;05347 -1;05936 -1;08742 -1;08997 -1;05631 -1;06572 -1;09687 -1;10266 -1;08425 -1;09015 -1;10692 -1;10912 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01229 P002.0680;04038 P002.0681;04303 P002.0653;05347 P002.0669;05936 P002.0655;06122 P002.0677;06532 P002.0657;08742 P002.0671;08997 P002.0659;05631 P002.0682;06572 P002.0661;08425 P002.0673;09015 P002.0663;09687 P002.0679;10266 P002.0693;10692 P002.0675;10912 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3340369) 67108864, degreeTerms% "01220 1;01225 -1;04923 -1;05292 -1;08264 -1;08413 -1;05347 -1;05936 -1;08742 -1;08997 -1;08280 -1;08776 -1;10394 -1;10679 -1;08425 -1;09015 -1;10692 -1;10912 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01225 P002.0680;04923 P002.0688;05292 P002.0654;05347 P002.0669;05936 P002.0655;08264 P002.0689;08413 P002.0658;08742 P002.0671;08997 P002.0659;08280 P002.0672;08776 P002.0662;08425 P002.0673;09015 P002.0663;10394 P002.0674;10679 P002.0666;10692 P002.0675;10912 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1278369) 67108864, degreeTerms% "01220 1;01221 -1;05165 -1;06151 -1;09555 -1;09695 -1;05631 -1;06572 -1;09687 -1;10266 -1;08280 -1;08776 -1;10394 -1;10679 -1;08425 -1;09015 -1;10692 -1;10912 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01221 P002.0680;05165 P002.0683;06151 P002.0660;05631 P002.0682;06572 P002.0661;08280 P002.0672;08776 P002.0662;08425 P002.0673;09015 P002.0663;09555 P002.0694;09695 P002.0686;09687 P002.0679;10266 P002.0693;10394 P002.0674;10679 P002.0666;10692 P002.0675;10912 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-486839) 16777216, degreeTerms% "05122 1;05128 -1;16290 -1;16944 -1;17041 -1;18531 -1;18123 -1;18862 -1;21968 -1;22590 -1;18233 -1;22200 -1;19073 -1;22776 -1;25680 -1;25889 -1;26040 -1;26800 -1;24150 -1;24218 -1;24736 -1;26434 -1;26500 -1;26610 -1;28121 -1;28243 -1;27432 -1;28300 -1;27741 -1;28420 -1;28520 -1;28641 -1;28762 -1;28906 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05128 R002.0854;16290 R002.0855;16944 R002.0856;17041 R002.0857;18531 R002.0858;18123 R002.0859;18862 R002.0860;21968 R002.0861;22590 R002.0862;18233 R002.0863;22200 R002.0864;19073 R002.0865;22776 R002.0866;25680 R002.0867;25889 R002.0868;26040 R002.0869;26800 R002.0870;24150 R002.0871;24218 R002.0872;24736 R002.0873;26434 R002.0874;26500 R002.0875;26610 R002.0876;28121 R002.0877;28243 R002.0878;27432 R002.0925;28300 R002.0880;27741 R002.0926;28420 R002.0882;28520 R002.0883;28641 R002.0884;28762 R002.0885;28906 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (649881) 67108864, degreeTerms% "05122 1;05127 -1;16418 -1;16944 -1;18390 -1;18531 -1;18434 -1;18862 -1;22526 -1;22590 -1;22059 -1;22200 -1;22687 -1;22776 -1;25842 -1;25889 -1;26734 -1;26800 -1;22151 -1;24218 -1;25743 -1;26434 -1;26072 -1;26610 -1;28177 -1;28243 -1;28269 -1;28300 -1;28354 -1;28420 -1;28575 -1;28641 -1;28828 -1;28906 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05127 R002.0854;16418 R002.0887;16944 R002.0856;18390 R002.0928;18531 R002.0858;18434 R002.0889;18862 R002.0860;22526 R002.0929;22590 R002.0862;22059 R002.0891;22200 R002.0864;22687 R002.0892;22776 R002.0866;25842 R002.0920;25889 R002.0868;26734 R002.0894;26800 R002.0870;22151 R002.0895;24218 R002.0872;25743 R002.0896;26434 R002.0874;26072 R002.0897;26610 R002.0876;28177 R002.0898;28243 R002.0878;28269 R002.0899;28300 R002.0880;28354 R002.0900;28420 R002.0882;28575 R002.0901;28641 R002.0884;28828 R002.0902;28906 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-820643) 67108864, degreeTerms% "05122 1;05126 -1;16704 -1;17041 -1;18390 -1;18531 -1;21832 -1;21968 -1;22526 -1;22590 -1;18946 -1;19073 -1;22687 -1;22776 -1;25994 -1;26040 -1;26734 -1;26800 -1;24492 -1;24736 -1;25743 -1;26434 -1;28087 -1;28121 -1;28177 -1;28243 -1;27485 -1;27741 -1;28354 -1;28420 -1;28696 -1;28762 -1;28828 -1;28906 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05126 R002.0854;16704 R002.0903;17041 R002.0857;18390 R002.0928;18531 R002.0858;21832 R002.0904;21968 R002.0861;22526 R002.0929;22590 R002.0862;18946 R002.0905;19073 R002.0865;22687 R002.0892;22776 R002.0866;25994 R002.0906;26040 R002.0869;26734 R002.0894;26800 R002.0870;24492 R002.0907;24736 R002.0873;25743 R002.0896;26434 R002.0874;28087 R002.0908;28121 R002.0877;28177 R002.0898;28243 R002.0878;27485 R002.0909;27741 R002.0926;28354 R002.0900;28420 R002.0882;28696 R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (885085) 33554432, degreeTerms% "05122 1;05125 -1;17927 -1;18123 -1;18434 -1;18862 -1;21832 -1;21968 -1;22526 -1;22590 -1;25627 -1;25680 -1;25842 -1;25889 -1;25994 -1;26040 -1;26734 -1;26800 -1;25960 -1;26500 -1;26072 -1;26610 -1;28087 -1;28121 -1;28177 -1;28243 -1;28465 -1;28520 -1;28575 -1;28641 -1;28696 -1;28762 -1;28828 -1;28906 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05125 R002.0854;17927 R002.0911;18123 R002.0859;18434 R002.0889;18862 R002.0860;21832 R002.0904;21968 R002.0861;22526 R002.0929;22590 R002.0862;25627 R002.0927;25680 R002.0867;25842 R002.0920;25889 R002.0868;25994 R002.0906;26040 R002.0869;26734 R002.0894;26800 R002.0870;25960 R002.0913;26500 R002.0875;26072 R002.0897;26610 R002.0876;28087 R002.0908;28121 R002.0877;28177 R002.0898;28243 R002.0878;28465 R002.0914;28520 R002.0883;28575 R002.0901;28641 R002.0884;28696 R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-130223) 33554432, degreeTerms% "05122 1;05124 -1;18002 -1;18233 -1;22059 -1;22200 -1;18946 -1;19073 -1;22687 -1;22776 -1;25627 -1;25680 -1;25842 -1;25889 -1;25994 -1;26040 -1;26734 -1;26800 -1;27406 -1;27432 -1;28269 -1;28300 -1;27485 -1;27741 -1;28354 -1;28420 -1;28465 -1;28520 -1;28575 -1;28641 -1;28696 -1;28762 -1;28828 -1;28906 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05124 R002.0854;18002 R002.0915;18233 R002.0863;22059 R002.0891;22200 R002.0864;18946 R002.0905;19073 R002.0865;22687 R002.0892;22776 R002.0866;25627 R002.0927;25680 R002.0867;25842 R002.0920;25889 R002.0868;25994 R002.0906;26040 R002.0869;26734 R002.0894;26800 R002.0870;27406 R002.0922;27432 R002.0925;28269 R002.0899;28300 R002.0880;27485 R002.0909;27741 R002.0926;28354 R002.0900;28420 R002.0882;28465 R002.0914;28520 R002.0883;28575 R002.0901;28641 R002.0884;28696 R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1172311) 67108864, degreeTerms% "05122 1;05123 -1;21790 -1;24150 -1;22151 -1;24218 -1;24492 -1;24736 -1;25743 -1;26434 -1;25960 -1;26500 -1;26072 -1;26610 -1;28087 -1;28121 -1;28177 -1;28243 -1;27406 -1;27432 -1;28269 -1;28300 -1;27485 -1;27741 -1;28354 -1;28420 -1;28465 -1;28520 -1;28575 -1;28641 -1;28696 -1;28762 -1;28828 -1;28906 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05123 R002.0854;21790 R002.0917;24150 R002.0871;22151 R002.0895;24218 R002.0872;24492 R002.0907;24736 R002.0873;25743 R002.0896;26434 R002.0874;25960 R002.0913;26500 R002.0875;26072 R002.0897;26610 R002.0876;28087 R002.0908;28121 R002.0877;28177 R002.0898;28243 R002.0878;27406 R002.0922;27432 R002.0925;28269 R002.0899;28300 R002.0880;27485 R002.0909;27741 R002.0926;28354 R002.0900;28420 R002.0882;28465 R002.0914;28520 R002.0883;28575 R002.0901;28641 R002.0884;28696 R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-961189) 16777216, degreeTerms% "01941 1;01943 -1;05135 -1;06317 -1;07207 -1;08800 -1;08580 -1;09133 -1;11979 -1;12081 -1;09592 -1;12581 -1;10028 -1;12744 -1;12824 -1;13000 -1;13133 -1;13359 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01943 P002.0921;05135 P002.0956;06317 P002.0926;07207 P002.0940;08800 P002.0927;08580 P002.0948;09133 P002.0928;11979 P002.0941;12081 P002.0929;09592 P003.0962;12581 P002.0954;10028 P002.0944;12744 P002.0958;12824 P003.0961;13000 P002.0936;13133 P002.0959;13359 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2188457) 67108864, degreeTerms% "01941 1;01951 -1;04535 -1;06317 -1;06159 -1;08800 -1;06315 -1;09133 -1;08798 -1;12081 -1;12315 -1;12581 -1;12418 -1;12744 -1;12579 -1;13000 -1;12743 -1;13359 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01951 P002.0921;04535 P002.0922;06159 P002.0923;06315 P002.0924;08798 P002.0925;06317 P002.0926;08800 P002.0927;09133 P002.0928;12081 P002.0929;12315 P002.0930;12418 P002.0931;12579 P003.0963;12743 P002.0933;12581 P002.0954;12744 P002.0958;13000 P002.0936;13359 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-50253) 1048576, degreeTerms% "01941 1;01947 -1;04843 -1;07207 -1;06159 -1;08800 -1;07204 -1;11979 -1;08798 -1;12081 -1;07289 -1;10028 -1;12418 -1;12744 -1;10024 -1;13133 -1;12743 -1;13359 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01947 P002.0921;04843 P002.0938;06159 P002.0923;07204 P002.0939;08798 P002.0925;07207 P002.0940;08800 P002.0927;11979 P002.0941;12081 P002.0929;07289 P002.0942;12418 P002.0931;10024 P002.0943;12743 P002.0933;10028 P002.0944;12744 P002.0958;13133 P002.0959;13359 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5606943) 67108864, degreeTerms% "01941 1;01944 -1;05132 -1;08580 -1;06315 -1;09133 -1;07204 -1;11979 -1;08798 -1;12081 -1;09587 -1;12824 -1;12579 -1;13000 -1;10024 -1;13133 -1;12743 -1;13359 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01944 P002.0921;05132 P002.0947;06315 P002.0924;07204 P002.0939;08798 P002.0925;08580 P002.0948;09133 P002.0928;11979 P002.0941;12081 P002.0929;09587 P003.0960;12579 P003.0963;10024 P002.0943;12743 P002.0933;12824 P003.0961;13000 P002.0936;13133 P002.0959;13359 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-505315) 67108864, degreeTerms% "01941 1;01942 -1;05996 -1;09592 -1;12315 -1;12581 -1;07289 -1;10028 -1;12418 -1;12744 -1;09587 -1;12824 -1;12579 -1;13000 -1;10024 -1;13133 -1;12743 -1;13359 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01942 P002.0921;05996 P002.0951;12315 P002.0930;07289 P002.0942;12418 P002.0931;09587 P003.0960;12579 P003.0963;10024 P002.0943;12743 P002.0933;09592 P003.0962;12581 P002.0954;10028 P002.0944;12744 P002.0958;12824 P003.0961;13000 P002.0936;13133 P002.0959;13359 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (68723) 33554432, degreeTerms% "05129 1;05135 -1;16291 -1;16946 -1;17044 -1;18533 -1;18124 -1;18863 -1;21969 -1;22591 -1;18235 -1;22203 -1;19076 -1;22780 -1;25681 -1;25890 -1;26042 -1;26801 -1;24156 -1;24223 -1;24739 -1;26440 -1;26508 -1;26618 -1;28122 -1;28244 -1;27434 -1;28302 -1;27743 -1;28421 -1;28521 -1;28642 -1;28763 -1;28907 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05135 R002.0854;16291 R002.0855;16946 R002.0856;17044 R002.0857;18533 R002.0858;18124 R002.0859;18863 R002.0860;21969 R002.0861;22591 R002.0862;18235 R002.0863;22203 R002.0864;19076 R002.0865;22780 R002.0866;25681 R002.0867;25890 R002.0868;26042 R002.0869;26801 R002.0870;24156 R002.0871;24223 R002.0923;24739 R002.0873;26440 R002.0924;26508 R002.0875;26618 R002.0876;28122 R002.0877;28244 R002.0878;27434 R002.0925;28302 R002.0880;27743 R002.0926;28421 R002.0882;28521 R002.0883;28642 R002.0884;28763 R002.0885;28907 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1725213) 67108864, degreeTerms% "05129 1;05134 -1;16424 -1;16946 -1;18397 -1;18533 -1;18447 -1;18863 -1;22534 -1;22591 -1;22061 -1;22203 -1;22690 -1;22780 -1;25843 -1;25890 -1;26735 -1;26801 -1;22164 -1;24223 -1;25758 -1;26440 -1;26079 -1;26618 -1;28178 -1;28244 -1;28271 -1;28302 -1;28355 -1;28421 -1;28576 -1;28642 -1;28829 -1;28907 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05134 R002.0854;16424 R002.0887;16946 R002.0856;18397 R002.0888;18533 R002.0858;18447 R002.0889;18863 R002.0860;22534 R002.0890;22591 R002.0862;22061 R002.0891;22203 R002.0864;22690 R002.0892;22780 R002.0866;25843 R002.0920;25890 R002.0868;26735 R002.0894;26801 R002.0870;22164 R002.0895;24223 R002.0923;25758 R002.0896;26440 R002.0924;26079 R002.0897;26618 R002.0876;28178 R002.0898;28244 R002.0878;28271 R002.0899;28302 R002.0880;28355 R002.0900;28421 R002.0882;28576 R002.0901;28642 R002.0884;28829 R002.0902;28907 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-165965) 8388608, degreeTerms% "05129 1;05133 -1;16718 -1;17044 -1;18397 -1;18533 -1;21833 -1;21969 -1;22534 -1;22591 -1;18948 -1;19076 -1;22690 -1;22780 -1;25998 -1;26042 -1;26735 -1;26801 -1;24512 -1;24739 -1;25758 -1;26440 -1;28088 -1;28122 -1;28178 -1;28244 -1;27502 -1;27743 -1;28355 -1;28421 -1;28697 -1;28763 -1;28829 -1;28907 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05133 R002.0854;16718 R002.0903;17044 R002.0857;18397 R002.0888;18533 R002.0858;21833 R002.0904;21969 R002.0861;22534 R002.0890;22591 R002.0862;18948 R002.0905;19076 R002.0865;22690 R002.0892;22780 R002.0866;25998 R002.0906;26042 R002.0869;26735 R002.0894;26801 R002.0870;24512 R002.0907;24739 R002.0873;25758 R002.0896;26440 R002.0924;28088 R002.0908;28122 R002.0877;28178 R002.0898;28244 R002.0878;27502 R002.0909;27743 R002.0926;28355 R002.0900;28421 R002.0882;28697 R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05040
end

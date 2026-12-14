module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1309033) 67108864, degreeTerms% "00601 1;00602 -1;02252 -1;02942 -1;03074 -1;03478 -1;03097 -1;03532 -1;03614 -1;03716 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00602 P001.0478;02252 P002.0814;02942 P002.0820;03074 P002.0772;03478 P002.0773;03097 P002.0781;03532 P002.0835;03614 P002.0822;03716 P002.0834"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-367385) 33554432, degreeTerms% "01667 1;01671 -1;04278 -1;04440 -1;06590 -1;06971 -1;06639 -1;06997 -1;09323 -1;09473 -1;07684 -1;08046 -1;10661 -1;10896 -1;10689 -1;10922 -1;11599 -1;11754 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01671 P002.0776;04278 P002.0818;04440 P002.0783;06590 P002.0799;06971 P002.0785;06639 P002.0800;06997 P002.0787;09323 P002.0801;09473 P002.0789;07684 P002.0819;08046 P002.0791;10661 P002.0803;10896 P002.0793;10689 P002.0804;10922 P002.0795;11599 P002.0805;11754 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-35661) 4194304, degreeTerms% "01667 1;01676 -1;04202 -1;04440 -1;05800 -1;06971 -1;05814 -1;06997 -1;08526 -1;09473 -1;07389 -1;08046 -1;10183 -1;10896 -1;10209 -1;10922 -1;11472 -1;11754 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01676 P002.0776;04202 P002.0782;04440 P002.0783;05800 P002.0823;06971 P002.0785;05814 P002.0786;06997 P002.0787;08526 P002.0815;09473 P002.0789;07389 P002.0790;08046 P002.0791;10183 P002.0792;10896 P002.0793;10209 P002.0794;10922 P002.0795;11472 P002.0796;11754 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (260463) 67108864, degreeTerms% "01667 1;01670 -1;05371 -1;06590 -1;05800 -1;06971 -1;08441 -1;09323 -1;08526 -1;09473 -1;09986 -1;10661 -1;10183 -1;10896 -1;11247 -1;11599 -1;11472 -1;11754 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01670 P002.0776;05371 P002.0807;05800 P002.0823;06590 P002.0799;06971 P002.0785;08441 P002.0808;08526 P002.0815;09323 P002.0801;09473 P002.0789;09986 P002.0809;10183 P002.0792;10661 P002.0803;10896 P002.0793;11247 P002.0810;11472 P002.0796;11599 P002.0805;11754 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-847819) 67108864, degreeTerms% "01667 1;01669 -1;05406 -1;06639 -1;05814 -1;06997 -1;08441 -1;09323 -1;08526 -1;09473 -1;10014 -1;10689 -1;10209 -1;10922 -1;11247 -1;11599 -1;11472 -1;11754 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01669 P002.0776;05406 P002.0816;05814 P002.0786;06639 P002.0800;06997 P002.0787;08441 P002.0808;08526 P002.0815;09323 P002.0801;09473 P002.0789;10014 P002.0812;10209 P002.0794;10689 P002.0804;10922 P002.0795;11247 P002.0810;11472 P002.0796;11599 P002.0805;11754 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-575351) 67108864, degreeTerms% "01667 1;01668 -1;07194 -1;07684 -1;07389 -1;08046 -1;09986 -1;10661 -1;10183 -1;10896 -1;10014 -1;10689 -1;10209 -1;10922 -1;11247 -1;11599 -1;11472 -1;11754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01668 P002.0776;07194 P002.0811;07389 P002.0790;07684 P002.0819;08046 P002.0791;09986 P002.0809;10183 P002.0792;10661 P002.0803;10896 P002.0793;10014 P002.0812;10209 P002.0794;10689 P002.0804;10922 P002.0795;11247 P002.0810;11472 P002.0796;11599 P002.0805;11754 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (45981) 16777216, degreeTerms% "01530 1;01539 -1;04154 -1;04398 -1;05690 -1;06860 -1;05744 -1;06914 -1;08480 -1;09406 -1;07360 -1;07986 -1;10115 -1;10797 -1;10142 -1;10829 -1;11344 -1;11684 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01539 P002.0776;04154 P002.0782;04398 P002.0783;05690 P002.0823;06860 P002.0785;05744 P002.0824;06914 P002.0787;08480 P006.2007;09406 P006.2008;07360 P002.0790;07986 P002.0791;10115 P002.0827;10797 P002.0828;10142 P002.0825;10829 P002.0826;11344 P002.0796;11684 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (267451) 33554432, degreeTerms% "01530 1;01534 -1;04277 -1;04398 -1;06464 -1;06860 -1;06513 -1;06914 -1;09222 -1;09406 -1;07683 -1;07986 -1;10479 -1;10797 -1;10584 -1;10829 -1;11529 -1;11684 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01534 P002.0776;04277 P002.0798;04398 P002.0783;06464 P002.0799;06860 P002.0785;06513 P002.0800;06914 P002.0787;09222 P002.0801;09406 P006.2008;07683 P002.0802;07986 P002.0791;10479 P002.0803;10797 P002.0828;10584 P002.0804;10829 P002.0826;11529 P002.0805;11684 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (29675) 8388608, degreeTerms% "01530 1;01533 -1;05217 -1;05690 -1;06464 -1;06860 -1;08340 -1;08480 -1;09222 -1;09406 -1;09860 -1;10115 -1;10479 -1;10797 -1;11119 -1;11344 -1;11529 -1;11684 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01533 P002.0776;05217 P002.0807;05690 P002.0823;06464 P002.0799;06860 P002.0785;08340 P002.0808;08480 P006.2007;09222 P002.0801;09406 P006.2008;09860 P002.0809;10115 P002.0827;10479 P002.0803;10797 P002.0828;11119 P002.0810;11344 P002.0796;11529 P002.0805;11684 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (38711) 33554432, degreeTerms% "01530 1;01532 -1;05308 -1;05744 -1;06513 -1;06914 -1;08340 -1;08480 -1;09222 -1;09406 -1;09951 -1;10142 -1;10584 -1;10829 -1;11119 -1;11344 -1;11529 -1;11684 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01532 P002.0776;05308 P002.0816;05744 P002.0824;06513 P002.0800;06914 P002.0787;08340 P002.0808;08480 P006.2007;09222 P002.0801;09406 P006.2008;09951 P002.0812;10142 P002.0825;10584 P002.0804;10829 P002.0826;11119 P002.0810;11344 P002.0796;11529 P002.0805;11684 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (360023) 67108864, degreeTerms% "01530 1;01531 -1;07160 -1;07360 -1;07683 -1;07986 -1;09860 -1;10115 -1;10479 -1;10797 -1;09951 -1;10142 -1;10584 -1;10829 -1;11119 -1;11344 -1;11529 -1;11684 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01531 P002.0776;07160 P002.0811;07360 P002.0790;07683 P002.0802;07986 P002.0791;09860 P002.0809;10115 P002.0827;10479 P002.0803;10797 P002.0828;09951 P002.0812;10142 P002.0825;10584 P002.0804;10829 P002.0826;11119 P002.0810;11344 P002.0796;11529 P002.0805;11684 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (661115) 67108864, degreeTerms% "04272 1;04278 -1;16051 -1;16100 -1;16978 -1;17259 -1;16993 -1;17268 -1;18899 -1;19367 -1;17148 -1;17367 -1;19162 -1;19681 -1;19170 -1;19690 -1;20865 -1;21004 -1;17317 -1;17387 -1;19590 -1;19711 -1;19599 -1;19720 -1;20982 -1;21018 -1;20187 -1;20455 -1;21142 -1;21265 -1;21147 -1;21270 -1;21338 -1;21378 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04278 P006.1998;16051 P006.1941;16100 P006.1942;16978 P006.1943;17259 P006.1944;16993 P006.1945;17268 P006.1946;18899 P006.1947;19367 P006.1948;17148 P006.1949;17367 P006.1950;19162 P006.1951;19681 P006.1952;19170 P006.1953;19690 P006.1954;20865 P006.1955;21004 P006.1956;17317 P006.1957;17387 P006.1958;19590 P006.1959;19711 P006.1960;19599 P006.1961;19720 P006.1962;20982 P006.1963;21018 P006.1964;20187 P006.1965;20455 P006.1966;21142 P006.1967;21265 P006.1968;21147 P006.2009;21270 P006.2010;21338 P006.1971;21378 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (123279) 67108864, degreeTerms% "04272 1;04277 -1;16061 -1;16100 -1;17004 -1;17259 -1;17008 -1;17268 -1;18911 -1;19367 -1;17302 -1;17367 -1;19560 -1;19681 -1;19569 -1;19690 -1;20961 -1;21004 -1;17162 -1;17387 -1;19183 -1;19711 -1;19192 -1;19720 -1;20874 -1;21018 -1;20198 -1;20455 -1;21155 -1;21265 -1;21165 -1;21270 -1;21347 -1;21378 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04277 P006.1998;16061 P006.1999;16100 P006.1942;17004 P006.1975;17259 P006.1944;17008 P006.2000;17268 P006.1946;18911 P006.1977;19367 P006.1948;17302 P006.1991;17367 P006.1950;19560 P006.1979;19681 P006.1952;19569 P006.1993;19690 P006.1954;20961 P006.1981;21004 P006.1956;17162 P006.2001;17387 P006.1958;19183 P006.1983;19711 P006.1960;19192 P006.2002;19720 P006.1962;20874 P006.1985;21018 P006.1964;20198 P006.1995;20455 P006.1966;21155 P006.1987;21265 P006.1968;21165 P006.1997;21270 P006.2010;21347 P006.1989;21378 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-32653) 33554432, degreeTerms% "04272 1;04276 -1;16880 -1;16978 -1;17004 -1;17259 -1;18846 -1;18899 -1;18911 -1;19367 -1;19062 -1;19162 -1;19560 -1;19681 -1;20830 -1;20865 -1;20961 -1;21004 -1;19083 -1;19590 -1;19183 -1;19711 -1;20844 -1;20982 -1;20874 -1;21018 -1;21106 -1;21142 -1;21155 -1;21265 -1;21292 -1;21338 -1;21347 -1;21378 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04276 P006.1998;16880 P006.1974;16978 P006.1943;17004 P006.1975;17259 P006.1944;18846 P006.1976;18899 P006.1947;18911 P006.1977;19367 P006.1948;19062 P006.1978;19162 P006.1951;19560 P006.1979;19681 P006.1952;20830 P006.1980;20865 P006.1955;20961 P006.1981;21004 P006.1956;19083 P006.1982;19590 P006.1959;19183 P006.1983;19711 P006.1960;20844 P006.1984;20982 P006.1963;20874 P006.1985;21018 P006.1964;21106 P006.1986;21142 P006.1967;21155 P006.1987;21265 P006.1968;21292 P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4747) 2097152, degreeTerms% "04272 1;04275 -1;16887 -1;16993 -1;17008 -1;17268 -1;18846 -1;18899 -1;18911 -1;19367 -1;19070 -1;19170 -1;19569 -1;19690 -1;20830 -1;20865 -1;20961 -1;21004 -1;19092 -1;19599 -1;19192 -1;19720 -1;20844 -1;20982 -1;20874 -1;21018 -1;21122 -1;21147 -1;21165 -1;21270 -1;21292 -1;21338 -1;21347 -1;21378 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04275 P006.1998;16887 P006.2003;16993 P006.1945;17008 P006.2000;17268 P006.1946;18846 P006.1976;18899 P006.1947;18911 P006.1977;19367 P006.1948;19070 P006.1992;19170 P006.1953;19569 P006.1993;19690 P006.1954;20830 P006.1980;20865 P006.1955;20961 P006.1981;21004 P006.1956;19092 P006.2004;19599 P006.1961;19192 P006.2002;19720 P006.1962;20844 P006.1984;20982 P006.1963;20874 P006.1985;21018 P006.1964;21122 P006.1996;21147 P006.2009;21165 P006.1997;21270 P006.2010;21292 P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1196269) 67108864, degreeTerms% "04272 1;04274 -1;17038 -1;17148 -1;17302 -1;17367 -1;19062 -1;19162 -1;19560 -1;19681 -1;19070 -1;19170 -1;19569 -1;19690 -1;20830 -1;20865 -1;20961 -1;21004 -1;20127 -1;20187 -1;20198 -1;20455 -1;21106 -1;21142 -1;21155 -1;21265 -1;21122 -1;21147 -1;21165 -1;21270 -1;21292 -1;21338 -1;21347 -1;21378 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04274 P006.1998;17038 P006.1990;17148 P006.1949;17302 P006.1991;17367 P006.1950;19062 P006.1978;19162 P006.1951;19560 P006.1979;19681 P006.1952;19070 P006.1992;19170 P006.1953;19569 P006.1993;19690 P006.1954;20830 P006.1980;20865 P006.1955;20961 P006.1981;21004 P006.1956;20127 P006.1994;20187 P006.1965;20198 P006.1995;20455 P006.1966;21106 P006.1986;21142 P006.1967;21155 P006.1987;21265 P006.1968;21122 P006.1996;21147 P006.2009;21165 P006.1997;21270 P006.2010;21292 P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1213) 4194304, degreeTerms% "04272 1;04273 -1;17052 -1;17317 -1;17162 -1;17387 -1;19083 -1;19590 -1;19183 -1;19711 -1;19092 -1;19599 -1;19192 -1;19720 -1;20844 -1;20982 -1;20874 -1;21018 -1;20127 -1;20187 -1;20198 -1;20455 -1;21106 -1;21142 -1;21155 -1;21265 -1;21122 -1;21147 -1;21165 -1;21270 -1;21292 -1;21338 -1;21347 -1;21378 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04273 P006.1998;17052 P006.2005;17317 P006.1957;17162 P006.2001;17387 P006.1958;19083 P006.1982;19590 P006.1959;19183 P006.1983;19711 P006.1960;19092 P006.2004;19599 P006.1961;19192 P006.2002;19720 P006.1962;20844 P006.1984;20982 P006.1963;20874 P006.1985;21018 P006.1964;20127 P006.1994;20187 P006.1965;20198 P006.1995;20455 P006.1966;21106 P006.1986;21142 P006.1967;21155 P006.1987;21265 P006.1968;21122 P006.1996;21147 P006.2009;21165 P006.1997;21270 P006.2010;21292 P006.1988;21338 P006.1971;21347 P006.1989;21378 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-85257) 33554432, degreeTerms% "00627 1;00632 -1;01555 -1;01805 -1;02837 -2;03391 -2;03545 -1;03728 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00632 P001.0478;01555 P002.0776;01805 P002.0769;02837 P002.0817;03391 P002.0771;02837 P002.0820;03391 P002.0773;03545 P002.0835;03728 P002.0834"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-356481) 16777216, degreeTerms% "00627 1;00629 -1;01692 -1;01805 -1;03053 -2;03391 -2;03630 -1;03728 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00629 P001.0478;01692 P002.0768;01805 P002.0769;03053 P002.0770;03391 P002.0771;03053 P002.0772;03391 P002.0773;03630 P002.0774;03728 P002.0834"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1179979) 67108864, degreeTerms% "00627 1;00628 -1;02120 -1;02837 -1;03053 -1;03391 -1;03155 -1;03545 -1;03630 -1;03728 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00628 P001.0604;02120 P002.0780;02837 P002.0817;03053 P002.0770;03391 P002.0771;03155 P002.0781;03545 P002.0835;03630 P002.0774;03728 P002.0834"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1179979) 67108864, degreeTerms% "00627 1;00628 -1;02120 -1;02837 -1;03053 -1;03391 -1;03155 -1;03545 -1;03630 -1;03728 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-152789) 33554432, degreeTerms% "01685 1;01688 -1;04284 -1;04446 -1;06604 -2;06984 -2;09329 -1;09479 -1;07690 -1;08052 -1;10668 -2;10903 -2;11604 -1;11759 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01688 P002.0776;04284 P002.0818;04446 P002.0783;06604 P002.0799;06984 P002.0785;06604 P002.0800;06984 P002.0787;09329 P002.0801;09479 P002.0789;07690 P002.0819;08052 P002.0791;10668 P002.0803;10903 P002.0793;10668 P002.0804;10903 P002.0795;11604 P002.0805;11759 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4585) 16777216, degreeTerms% "01685 1;01692 -1;04207 -1;04446 -1;05807 -2;06984 -2;08532 -1;09479 -1;07394 -1;08052 -1;10190 -2;10903 -2;11478 -1;11759 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01692 P002.0776;04207 P002.0782;04446 P002.0783;05807 P002.0784;06984 P002.0785;05807 P002.0786;06984 P002.0787;08532 P002.0788;09479 P002.0789;07394 P002.0790;08052 P002.0791;10190 P002.0792;10903 P002.0793;10190 P002.0794;10903 P002.0795;11478 P002.0796;11759 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-189919) 67108864, degreeTerms% "01685 1;01687 -1;05385 -1;06604 -1;05807 -1;06984 -1;08455 -1;09329 -1;08532 -1;09479 -1;09993 -1;10668 -1;10190 -1;10903 -1;11253 -1;11604 -1;11478 -1;11759 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01687 P002.0806;05385 P002.0807;05807 P002.0784;06604 P002.0799;06984 P002.0785;08455 P002.0808;08532 P002.0788;09329 P002.0801;09479 P002.0789;09993 P002.0809;10190 P002.0792;10668 P002.0803;10903 P002.0793;11253 P002.0810;11478 P002.0796;11604 P002.0805;11759 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-189919) 67108864, degreeTerms% "01685 1;01687 -1;05385 -1;06604 -1;05807 -1;06984 -1;08455 -1;09329 -1;08532 -1;09479 -1;09993 -1;10668 -1;10190 -1;10903 -1;11253 -1;11604 -1;11478 -1;11759 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1892877) 67108864, degreeTerms% "01685 1;01686 -1;07200 -1;07690 -1;07394 -1;08052 -1;09993 -2;10668 -2;10190 -2;10903 -2;11253 -1;11604 -1;11478 -1;11759 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01686 P002.0776;07200 P002.0811;07394 P002.0790;07690 P002.0819;08052 P002.0791;09993 P002.0809;10190 P002.0792;10668 P002.0803;10903 P002.0793;09993 P002.0812;10190 P002.0794;10668 P002.0804;10903 P002.0795;11253 P002.0810;11478 P002.0796;11604 P002.0805;11759 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1432509) 67108864, degreeTerms% "01548 1;01555 -1;04159 -1;04404 -1;05702 -2;06873 -2;08486 -1;09411 -1;07365 -1;07992 -1;10121 -2;10803 -2;11350 -1;11690 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01555 P002.0776;04159 P002.0782;04404 P002.0783;05702 P002.0823;06873 P002.0785;05702 P002.0824;06873 P002.0787;08486 P006.2007;09411 P006.2008;07365 P002.0790;07992 P002.0791;10121 P002.0827;10803 P002.0828;10121 P002.0825;10803 P002.0826;11350 P002.0796;11690 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-539265) 33554432, degreeTerms% "01548 1;01551 -1;04283 -1;04404 -1;06471 -2;06873 -2;09228 -1;09411 -1;07689 -1;07992 -1;10493 -2;10803 -2;11535 -1;11690 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01551 P002.0776;04283 P002.0798;04404 P002.0783;06471 P002.0799;06873 P002.0785;06471 P002.0800;06873 P002.0787;09228 P002.0801;09411 P006.2008;07689 P002.0802;07992 P002.0791;10493 P002.0803;10803 P002.0828;10493 P002.0804;10803 P002.0826;11535 P002.0805;11690 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (145675) 33554432, degreeTerms% "01548 1;01550 -1;05231 -1;05702 -1;06471 -1;06873 -1;08347 -1;08486 -1;09228 -1;09411 -1;09874 -1;10121 -1;10493 -1;10803 -1;11125 -1;11350 -1;11535 -1;11690 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01550 P002.0806;05231 P002.0807;05702 P002.0823;06471 P002.0799;06873 P002.0785;08347 P002.0808;08486 P006.2007;09228 P002.0801;09411 P006.2008;09874 P002.0809;10121 P002.0827;10493 P002.0803;10803 P002.0828;11125 P002.0810;11350 P002.0796;11535 P002.0805;11690 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (145675) 33554432, degreeTerms% "01548 1;01550 -1;05231 -1;05702 -1;06471 -1;06873 -1;08347 -1;08486 -1;09228 -1;09411 -1;09874 -1;10121 -1;10493 -1;10803 -1;11125 -1;11350 -1;11535 -1;11690 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1365607) 67108864, degreeTerms% "01548 1;01549 -1;07166 -1;07365 -1;07689 -1;07992 -1;09874 -2;10121 -2;10493 -2;10803 -2;11125 -1;11350 -1;11535 -1;11690 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01549 P002.0776;07166 P002.0811;07365 P002.0790;07689 P002.0802;07992 P002.0791;09874 P002.0809;10121 P002.0827;10493 P002.0803;10803 P002.0828;09874 P002.0812;10121 P002.0825;10493 P002.0804;10803 P002.0826;11125 P002.0810;11350 P002.0796;11535 P002.0805;11690 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (75177) 67108864, degreeTerms% "04279 1;04284 -1;16052 -1;16101 -1;16980 -2;17261 -2;18900 -1;19368 -1;17149 -1;17368 -1;19163 -2;19682 -2;20866 -1;21005 -1;17318 -1;17388 -1;19592 -2;19713 -2;20983 -1;21019 -1;20188 -1;20456 -1;21143 -2;21266 -2;21339 -1;21379 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04284 P006.1998;16052 P006.1941;16101 P006.1942;16980 P006.1943;17261 P006.1944;16980 P006.1945;17261 P006.1946;18900 P006.1947;19368 P006.1948;17149 P006.1949;17368 P006.1950;19163 P006.1951;19682 P006.1952;19163 P006.1953;19682 P006.1954;20866 P006.1955;21005 P006.1956;17318 P006.1957;17388 P006.1958;19592 P006.1959;19713 P006.1960;19592 P006.1961;19713 P006.1962;20983 P006.1963;21019 P006.1964;20188 P006.1965;20456 P006.1966;21143 P006.2011;21266 P006.2012;21143 P006.2009;21266 P006.2010;21339 P006.1971;21379 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-304129) 16777216, degreeTerms% "04279 1;04283 -1;16062 -1;16101 -1;17005 -2;17261 -2;18912 -1;19368 -1;17303 -1;17368 -1;19561 -2;19682 -2;20962 -1;21005 -1;17163 -1;17388 -1;19185 -2;19713 -2;20875 -1;21019 -1;20199 -1;20456 -1;21157 -2;21266 -2;21348 -1;21379 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04283 P006.1998;16062 P006.1999;16101 P006.1942;17005 P006.1975;17261 P006.1944;17005 P006.2000;17261 P006.1946;18912 P006.1977;19368 P006.1948;17303 P006.1991;17368 P006.1950;19561 P006.1979;19682 P006.1952;19561 P006.1993;19682 P006.1954;20962 P006.1981;21005 P006.1956;17163 P006.2001;17388 P006.1958;19185 P006.1983;19713 P006.1960;19185 P006.2002;19713 P006.1962;20875 P006.1985;21019 P006.1964;20199 P006.1995;20456 P006.1966;21157 P006.1987;21266 P006.2012;21157 P006.1997;21266 P006.2010;21348 P006.1989;21379 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-294947) 67108864, degreeTerms% "04279 1;04282 -1;16881 -1;16980 -1;17005 -1;17261 -1;18847 -1;18900 -1;18912 -1;19368 -1;19063 -1;19163 -1;19561 -1;19682 -1;20831 -1;20866 -1;20962 -1;21005 -1;19085 -1;19592 -1;19185 -1;19713 -1;20845 -1;20983 -1;20875 -1;21019 -1;21108 -1;21143 -1;21157 -1;21266 -1;21293 -1;21339 -1;21348 -1;21379 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04282 P006.2006;16881 P006.1974;16980 P006.1943;17005 P006.1975;17261 P006.1944;18847 P006.1976;18900 P006.1947;18912 P006.1977;19368 P006.1948;19063 P006.1978;19163 P006.1951;19561 P006.1979;19682 P006.1952;20831 P006.1980;20866 P006.1955;20962 P006.1981;21005 P006.1956;19085 P006.1982;19592 P006.1959;19185 P006.1983;19713 P006.1960;20845 P006.1984;20983 P006.1963;20875 P006.1985;21019 P006.1964;21108 P006.1986;21143 P006.2011;21157 P006.1987;21266 P006.2012;21293 P006.1988;21339 P006.1971;21348 P006.1989;21379 P006.1972"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-294947) 67108864, degreeTerms% "04279 1;04282 -1;16881 -1;16980 -1;17005 -1;17261 -1;18847 -1;18900 -1;18912 -1;19368 -1;19063 -1;19163 -1;19561 -1;19682 -1;20831 -1;20866 -1;20962 -1;21005 -1;19085 -1;19592 -1;19185 -1;19713 -1;20845 -1;20983 -1;20875 -1;21019 -1;21108 -1;21143 -1;21157 -1;21266 -1;21293 -1;21339 -1;21348 -1;21379 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-89795) 8388608, degreeTerms% "04279 1;04281 -1;17039 -1;17149 -1;17303 -1;17368 -1;19063 -2;19163 -2;19561 -2;19682 -2;20831 -1;20866 -1;20962 -1;21005 -1;20128 -1;20188 -1;20199 -1;20456 -1;21108 -2;21143 -2;21157 -2;21266 -2;21293 -1;21339 -1;21348 -1;21379 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04281 P006.1998;17039 P006.1990;17149 P006.1949;17303 P006.1991;17368 P006.1950;19063 P006.1978;19163 P006.1951;19561 P006.1979;19682 P006.1952;19063 P006.1992;19163 P006.1953;19561 P006.1993;19682 P006.1954;20831 P006.1980;20866 P006.1955;20962 P006.1981;21005 P006.1956;20128 P006.1994;20188 P006.1965;20199 P006.1995;20456 P006.1966;21108 P006.1986;21143 P006.2011;21157 P006.1987;21266 P006.2012;21108 P006.1996;21143 P006.2009;21157 P006.1997;21266 P006.2010;21293 P006.1988;21339 P006.1971;21348 P006.1989;21379 P006.1972"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (215155) 67108864, degreeTerms% "04279 1;04280 -1;17053 -1;17318 -1;17163 -1;17388 -1;19085 -2;19592 -2;19185 -2;19713 -2;20845 -1;20983 -1;20875 -1;21019 -1;20128 -1;20188 -1;20199 -1;20456 -1;21108 -2;21143 -2;21157 -2;21266 -2;21293 -1;21339 -1;21348 -1;21379 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04280 P006.1998;17053 P006.2005;17318 P006.1957;17163 P006.2001;17388 P006.1958;19085 P006.1982;19592 P006.1959;19185 P006.1983;19713 P006.1960;19085 P006.2004;19592 P006.1961;19185 P006.2002;19713 P006.1962;20845 P006.1984;20983 P006.1963;20875 P006.1985;21019 P006.1964;20128 P006.1994;20188 P006.1965;20199 P006.1995;20456 P006.1966;21108 P006.1986;21143 P006.2011;21157 P006.1987;21266 P006.2012;21108 P006.1996;21143 P006.2009;21157 P006.1997;21266 P006.2010;21293 P006.1988;21339 P006.1971;21348 P006.1989;21379 P006.1972"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (70343) 67108864, degreeTerms% "01567 1;01576 -1;04166 -1;04410 -1;05716 -1;06880 -1;05756 -1;06920 -1;08496 -1;09417 -1;07341 -1;07960 -1;10122 -1;10804 -1;10148 -1;10835 -1;11357 -1;11697 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01576 P002.0776;04166 P002.0782;04410 P002.0783;05716 P002.0823;06880 P002.0785;05756 P002.0824;06920 P002.0787;08496 P006.2007;09417 P006.2008;07341 P002.0790;07960 P002.0791;10122 P002.0792;10804 P002.0793;10148 P002.0825;10835 P002.0826;11357 P002.0796;11697 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-300219) 67108864, degreeTerms% "01567 1;01571 -1;04290 -1;04410 -1;06478 -1;06880 -1;06520 -1;06920 -1;09235 -1;09417 -1;07659 -1;07960 -1;10486 -1;10804 -1;10542 -1;10835 -1;11542 -1;11697 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01571 P002.0776;04290 P002.0798;04410 P002.0783;06478 P002.0799;06880 P002.0785;06520 P002.0800;06920 P002.0787;09235 P002.0801;09417 P006.2008;07659 P002.0802;07960 P002.0791;10486 P002.0803;10804 P002.0793;10542 P002.0804;10835 P002.0826;11542 P002.0805;11697 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (210533) 33554432, degreeTerms% "01567 1;01570 -1;05238 -1;05716 -1;06478 -1;06880 -1;08360 -1;08496 -1;09235 -1;09417 -1;09867 -1;10122 -1;10486 -1;10804 -1;11132 -1;11357 -1;11542 -1;11697 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01570 P002.0776;05238 P002.0807;05716 P002.0823;06478 P002.0799;06880 P002.0785;08360 P002.0808;08496 P006.2007;09235 P002.0801;09417 P006.2008;09867 P002.0809;10122 P002.0792;10486 P002.0803;10804 P002.0793;11132 P002.0810;11357 P002.0796;11542 P002.0805;11697 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1456501) 33554432, degreeTerms% "01567 1;01569 -1;05315 -1;05756 -1;06520 -1;06920 -1;08360 -1;08496 -1;09235 -1;09417 -1;09916 -1;10148 -1;10542 -1;10835 -1;11132 -1;11357 -1;11542 -1;11697 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01569 P002.0776;05315 P002.0816;05756 P002.0824;06520 P002.0800;06920 P002.0787;08360 P002.0808;08496 P006.2007;09235 P002.0801;09417 P006.2008;09916 P002.0812;10148 P002.0825;10542 P002.0804;10835 P002.0826;11132 P002.0810;11357 P002.0796;11542 P002.0805;11697 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (50045) 33554432, degreeTerms% "01567 1;01568 -1;07140 -1;07341 -1;07659 -1;07960 -1;09867 -1;10122 -1;10486 -1;10804 -1;09916 -1;10148 -1;10542 -1;10835 -1;11132 -1;11357 -1;11542 -1;11697 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01568 P002.0776;07140 P002.0811;07341 P002.0790;07659 P002.0802;07960 P002.0791;09867 P002.0809;10122 P002.0792;10486 P002.0803;10804 P002.0793;09916 P002.0812;10148 P002.0825;10542 P002.0804;10835 P002.0826;11132 P002.0810;11357 P002.0796;11542 P002.0805;11697 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (225363) 67108864, degreeTerms% "04285 1;04291 -1;16053 -1;16102 -1;16981 -1;17262 -1;16994 -1;17269 -1;18901 -1;19369 -1;17150 -1;17369 -1;19164 -1;19683 -1;19171 -1;19691 -1;20867 -1;21006 -1;17315 -1;17385 -1;19591 -1;19712 -1;19596 -1;19717 -1;20984 -1;21020 -1;20182 -1;20450 -1;21143 -1;21266 -1;21148 -1;21271 -1;21340 -1;21380 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04291 P006.1998;16053 P006.1941;16102 P006.1942;16981 P006.1943;17262 P006.1944;16994 P006.1945;17269 P006.1946;18901 P006.1947;19369 P006.1948;17150 P006.1949;17369 P006.1950;19164 P006.1951;19683 P006.1952;19171 P006.1953;19691 P006.1954;20867 P006.1955;21006 P006.1956;17315 P006.1957;17385 P006.1958;19591 P006.1959;19712 P006.1960;19596 P006.1961;19717 P006.1962;20984 P006.1963;21020 P006.1964;20182 P006.1965;20450 P006.1966;21143 P006.1967;21266 P006.1968;21148 P006.1969;21271 P006.1970;21340 P006.1971;21380 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1727589) 67108864, degreeTerms% "04285 1;04290 -1;16063 -1;16102 -1;17006 -1;17262 -1;17009 -1;17269 -1;18913 -1;19369 -1;17304 -1;17369 -1;19562 -1;19683 -1;19570 -1;19691 -1;20963 -1;21006 -1;17160 -1;17385 -1;19184 -1;19712 -1;19189 -1;19717 -1;20876 -1;21020 -1;20195 -1;20450 -1;21156 -1;21266 -1;21162 -1;21271 -1;21349 -1;21380 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04290 P006.1998;16063 P006.1999;16102 P006.1942;17006 P006.1975;17262 P006.1944;17009 P006.2000;17269 P006.1946;18913 P006.1977;19369 P006.1948;17304 P006.1991;17369 P006.1950;19562 P006.1979;19683 P006.1952;19570 P006.1993;19691 P006.1954;20963 P006.1981;21006 P006.1956;17160 P006.2001;17385 P006.1958;19184 P006.1983;19712 P006.1960;19189 P006.2002;19717 P006.1962;20876 P006.1985;21020 P006.1964;20195 P006.1995;20450 P006.1966;21156 P006.1987;21266 P006.1968;21162 P006.1997;21271 P006.1970;21349 P006.1989;21380 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-208103) 16777216, degreeTerms% "04285 1;04289 -1;16882 -1;16981 -1;17006 -1;17262 -1;18848 -1;18901 -1;18913 -1;19369 -1;19064 -1;19164 -1;19562 -1;19683 -1;20832 -1;20867 -1;20963 -1;21006 -1;19084 -1;19591 -1;19184 -1;19712 -1;20846 -1;20984 -1;20876 -1;21020 -1;21107 -1;21143 -1;21156 -1;21266 -1;21294 -1;21340 -1;21349 -1;21380 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04289 P006.1998;16882 P006.1974;16981 P006.1943;17006 P006.1975;17262 P006.1944;18848 P006.1976;18901 P006.1947;18913 P006.1977;19369 P006.1948;19064 P006.1978;19164 P006.1951;19562 P006.1979;19683 P006.1952;20832 P006.1980;20867 P006.1955;20963 P006.1981;21006 P006.1956;19084 P006.1982;19591 P006.1959;19184 P006.1983;19712 P006.1960;20846 P006.1984;20984 P006.1963;20876 P006.1985;21020 P006.1964;21107 P006.1986;21143 P006.1967;21156 P006.1987;21266 P006.1968;21294 P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2305113) 67108864, degreeTerms% "04285 1;04288 -1;16888 -1;16994 -1;17009 -1;17269 -1;18848 -1;18901 -1;18913 -1;19369 -1;19071 -1;19171 -1;19570 -1;19691 -1;20832 -1;20867 -1;20963 -1;21006 -1;19089 -1;19596 -1;19189 -1;19717 -1;20846 -1;20984 -1;20876 -1;21020 -1;21116 -1;21148 -1;21162 -1;21271 -1;21294 -1;21340 -1;21349 -1;21380 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04288 P006.1998;16888 P006.2003;16994 P006.1945;17009 P006.2000;17269 P006.1946;18848 P006.1976;18901 P006.1947;18913 P006.1977;19369 P006.1948;19071 P006.1992;19171 P006.1953;19570 P006.1993;19691 P006.1954;20832 P006.1980;20867 P006.1955;20963 P006.1981;21006 P006.1956;19089 P006.2004;19596 P006.1961;19189 P006.2002;19717 P006.1962;20846 P006.1984;20984 P006.1963;20876 P006.1985;21020 P006.1964;21116 P006.1996;21148 P006.1969;21162 P006.1997;21271 P006.1970;21294 P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (569847) 16777216, degreeTerms% "04285 1;04287 -1;17040 -1;17150 -1;17304 -1;17369 -1;19064 -1;19164 -1;19562 -1;19683 -1;19071 -1;19171 -1;19570 -1;19691 -1;20832 -1;20867 -1;20963 -1;21006 -1;20122 -1;20182 -1;20195 -1;20450 -1;21107 -1;21143 -1;21156 -1;21266 -1;21116 -1;21148 -1;21162 -1;21271 -1;21294 -1;21340 -1;21349 -1;21380 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04287 P006.1998;17040 P006.1990;17150 P006.1949;17304 P006.1991;17369 P006.1950;19064 P006.1978;19164 P006.1951;19562 P006.1979;19683 P006.1952;19071 P006.1992;19171 P006.1953;19570 P006.1993;19691 P006.1954;20832 P006.1980;20867 P006.1955;20963 P006.1981;21006 P006.1956;20122 P006.1994;20182 P006.1965;20195 P006.1995;20450 P006.1966;21107 P006.1986;21143 P006.1967;21156 P006.1987;21266 P006.1968;21116 P006.1996;21148 P006.1969;21162 P006.1997;21271 P006.1970;21294 P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (869549) 67108864, degreeTerms% "04285 1;04286 -1;17050 -1;17315 -1;17160 -1;17385 -1;19084 -1;19591 -1;19184 -1;19712 -1;19089 -1;19596 -1;19189 -1;19717 -1;20846 -1;20984 -1;20876 -1;21020 -1;20122 -1;20182 -1;20195 -1;20450 -1;21107 -1;21143 -1;21156 -1;21266 -1;21116 -1;21148 -1;21162 -1;21271 -1;21294 -1;21340 -1;21349 -1;21380 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04286 P006.1998;17050 P006.2005;17315 P006.1957;17160 P006.2001;17385 P006.1958;19084 P006.1982;19591 P006.1959;19184 P006.1983;19712 P006.1960;19089 P006.2004;19596 P006.1961;19189 P006.2002;19717 P006.1962;20846 P006.1984;20984 P006.1963;20876 P006.1985;21020 P006.1964;20122 P006.1994;20182 P006.1965;20195 P006.1995;20450 P006.1966;21107 P006.1986;21143 P006.1967;21156 P006.1987;21266 P006.1968;21116 P006.1996;21148 P006.1969;21162 P006.1997;21271 P006.1970;21294 P006.1988;21340 P006.1971;21349 P006.1989;21380 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows02976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-535929) 33554432, degreeTerms% "00654 1;00657 -1;01597 -1;01818 -1;02879 -1;03408 -1;03018 -1;03491 -1;03578 -1;03745 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00657 P003.0998;01597 P002.0776;01818 P002.0769;02879 P002.0817;03408 P002.0771;03018 P002.0820;03491 P002.0773;03578 P002.0813;03745 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-535929) 33554432, degreeTerms% "00654 1;00657 -1;01597 -1;01818 -1;02879 -1;03408 -1;03018 -1;03491 -1;03578 -1;03745 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-7215941) 67108864, degreeTerms% "00654 1;00656 -1;02059 -1;02879 -2;03408 -1;03116 -1;03578 -2;03745 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00656 P001.0478;02059 P002.0780;02879 P002.0817;02879 P002.0821;03408 P002.0771;03116 P002.0781;03578 P002.0813;03578 P002.0822;03745 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-28369) 524288, degreeTerms% "00654 1;00655 -1;02270 -1;03018 -2;03491 -1;03116 -1;03578 -2;03745 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00655 P001.0478;02270 P002.0814;03018 P002.0820;03018 P002.0829;03491 P002.0773;03116 P002.0781;03578 P002.0813;03578 P002.0822;03745 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-492673) 16777216, degreeTerms% "01588 1;01592 -1;04296 -1;04416 -1;06485 -1;06887 -1;06541 -1;06933 -1;09249 -1;09430 -1;07695 -1;08006 -1;10507 -1;10816 -1;10605 -1;10869 -1;11567 -1;11722 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01592 P002.0776;04296 P002.0798;04416 P002.0783;06485 P002.0799;06887 P002.0785;06541 P002.0800;06933 P002.0787;09249 P002.0801;09430 P002.0789;07695 P002.0802;08006 P002.0791;10507 P002.0803;10816 P002.0793;10605 P002.0804;10869 P002.0826;11567 P002.0805;11722 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1460523) 67108864, degreeTerms% "01588 1;01597 -1;04172 -1;04416 -1;05723 -1;06887 -1;05777 -1;06933 -1;08503 -1;09430 -1;07371 -1;08006 -1;10129 -1;10816 -1;10175 -1;10869 -1;11385 -1;11722 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01597 P002.0776;04172 P002.0782;04416 P002.0783;05723 P002.0823;06887 P002.0785;05777 P002.0824;06933 P002.0787;08503 P002.0815;09430 P002.0789;07371 P002.0790;08006 P002.0791;10129 P002.0792;10816 P002.0793;10175 P002.0825;10869 P002.0826;11385 P002.0796;11722 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-627463) 67108864, degreeTerms% "01588 1;01591 -1;05245 -1;06485 -1;05723 -1;06887 -1;08367 -1;09249 -1;08503 -1;09430 -1;09881 -1;10507 -1;10129 -1;10816 -1;11160 -1;11567 -1;11385 -1;11722 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01591 P002.0776;05245 P002.0807;05723 P002.0823;06485 P002.0799;06887 P002.0785;08367 P002.0808;08503 P002.0815;09249 P002.0801;09430 P002.0789;09881 P002.0809;10129 P002.0792;10507 P002.0803;10816 P002.0793;11160 P002.0810;11385 P002.0796;11567 P002.0805;11722 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-999215) 67108864, degreeTerms% "01588 1;01590 -1;05336 -1;06541 -1;05777 -1;06933 -1;08367 -1;09249 -1;08503 -1;09430 -1;09965 -1;10605 -1;10175 -1;10869 -1;11160 -1;11567 -1;11385 -1;11722 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01590 P002.0776;05336 P002.0816;05777 P002.0824;06541 P002.0800;06933 P002.0787;08367 P002.0808;08503 P002.0815;09249 P002.0801;09430 P002.0789;09965 P002.0812;10175 P002.0825;10605 P002.0804;10869 P002.0826;11160 P002.0810;11385 P002.0796;11567 P002.0805;11722 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-37757) 33554432, degreeTerms% "01588 1;01589 -1;07173 -1;07695 -1;07371 -1;08006 -1;09881 -1;10507 -1;10129 -1;10816 -1;09965 -1;10605 -1;10175 -1;10869 -1;11160 -1;11567 -1;11385 -1;11722 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01589 P002.0776;07173 P002.0811;07371 P002.0790;07695 P002.0802;08006 P002.0791;09881 P002.0809;10129 P002.0792;10507 P002.0803;10816 P002.0793;09965 P002.0812;10175 P002.0825;10605 P002.0804;10869 P002.0826;11160 P002.0810;11385 P002.0796;11567 P002.0805;11722 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (916335) 67108864, degreeTerms% "04292 1;04296 -1;16054 -1;16103 -1;16982 -1;17263 -1;16996 -1;17270 -1;18902 -1;19370 -1;17152 -1;17372 -2;19165 -1;19685 -2;19174 -1;19695 -2;20868 -1;21008 -2;17306 -1;19564 -1;19574 -1;20965 -1;20190 -1;20457 -1;21144 -1;21267 -1;21154 -1;21274 -1;21341 -1;21381 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04296 P006.1940;16054 P006.1941;16103 P006.1942;16982 P006.1943;17263 P006.1944;16996 P006.1945;17270 P006.1946;18902 P006.1947;19370 P006.1948;17152 P006.1949;17372 P006.1950;19165 P006.1951;19685 P006.1952;19174 P006.1953;19695 P006.1954;20868 P006.1955;21008 P006.1956;17306 P006.1957;17372 P006.1958;19564 P006.1959;19685 P006.1960;19574 P006.1961;19695 P006.1962;20965 P006.1963;21008 P006.1964;20190 P006.1965;20457 P006.1966;21144 P006.1967;21267 P006.1968;21154 P006.2009;21274 P006.2010;21341 P006.1971;21381 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (916335) 67108864, degreeTerms% "04292 1;04296 -1;16054 -1;16103 -1;16982 -1;17263 -1;16996 -1;17270 -1;18902 -1;19370 -1;17306 -1;17372 -2;19564 -1;19685 -2;19574 -1;19695 -2;20965 -1;21008 -2;17152 -1;19165 -1;19174 -1;20868 -1;20190 -1;20457 -1;21144 -1;21267 -1;21154 -1;21274 -1;21341 -1;21381 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04296 P006.1940;16054 P006.1941;16103 P006.1942;16982 P006.1943;17263 P006.1944;16996 P006.1945;17270 P006.1946;18902 P006.1947;19370 P006.1948;17152 P006.1949;17372 P006.1950;19165 P006.1951;19685 P006.1952;19174 P006.1953;19695 P006.1954;20868 P006.1955;21008 P006.1956;17306 P006.1957;17372 P006.1958;19564 P006.1959;19685 P006.1960;19574 P006.1961;19695 P006.1962;20965 P006.1963;21008 P006.1964;20190 P006.1965;20457 P006.1966;21144 P006.1967;21267 P006.1968;21154 P006.2009;21274 P006.2010;21341 P006.1971;21381 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1715231) 67108864, degreeTerms% "04292 1;04295 -1;16883 -1;16982 -2;17263 -1;18849 -1;18902 -2;19370 -1;19065 -2;19165 -2;19564 -2;19685 -2;20833 -2;20868 -2;20965 -2;21008 -2;21109 -1;21144 -2;21267 -1;21295 -1;21341 -2;21381 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04295 P006.1940;16883 P006.1974;16982 P006.1943;16982 P006.1975;17263 P006.1944;18849 P006.1976;18902 P006.1947;18902 P006.1977;19370 P006.1948;19065 P006.1978;19165 P006.1951;19564 P006.1979;19685 P006.1952;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;19065 P006.1982;19564 P006.1959;19165 P006.1983;19685 P006.1960;20833 P006.1984;20965 P006.1963;20868 P006.1985;21008 P006.1964;21109 P006.1986;21144 P006.1967;21144 P006.1987;21267 P006.1968;21295 P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1939953) 67108864, degreeTerms% "04292 1;04294 -1;16889 -1;16996 -2;17270 -1;18849 -1;18902 -2;19370 -1;19074 -2;19174 -2;19574 -2;19695 -2;20833 -2;20868 -2;20965 -2;21008 -2;21123 -1;21154 -2;21274 -1;21295 -1;21341 -2;21381 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04294 P006.1940;16889 P006.2003;16996 P006.1945;16996 P006.2000;17270 P006.1946;18849 P006.1976;18902 P006.1947;18902 P006.1977;19370 P006.1948;19074 P006.1992;19174 P006.1953;19574 P006.1993;19695 P006.1954;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;19074 P006.2004;19574 P006.1961;19174 P006.2002;19695 P006.1962;20833 P006.1984;20965 P006.1963;20868 P006.1985;21008 P006.1964;21123 P006.1996;21154 P006.2009;21154 P006.2013;21274 P006.2010;21295 P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (32255) 67108864, degreeTerms% "04292 1;04293 -1;17042 -1;17152 -1;17306 -1;17372 -1;19065 -1;19165 -1;19564 -1;19685 -1;19074 -1;19174 -1;19574 -1;19695 -1;20833 -1;20868 -1;20965 -1;21008 -1;20129 -1;20190 -2;20457 -1;21109 -1;21144 -2;21267 -1;21123 -1;21154 -2;21274 -1;21295 -1;21341 -2;21381 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04293 P006.1940;17042 P006.1990;17152 P006.1949;17306 P006.1991;17372 P006.1950;19065 P006.1978;19165 P006.1951;19564 P006.1979;19685 P006.1952;19074 P006.1992;19174 P006.1953;19574 P006.1993;19695 P006.1954;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;20129 P006.1994;20190 P006.1965;20190 P006.1995;20457 P006.1966;21109 P006.1986;21144 P006.1967;21144 P006.1987;21267 P006.1968;21123 P006.1996;21154 P006.2009;21154 P006.2013;21274 P006.2010;21295 P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (32255) 67108864, degreeTerms% "04292 1;04293 -1;17042 -1;17306 -1;17152 -1;17372 -1;19065 -1;19564 -1;19165 -1;19685 -1;19074 -1;19574 -1;19174 -1;19695 -1;20833 -1;20965 -1;20868 -1;21008 -1;20129 -1;20190 -2;20457 -1;21109 -1;21144 -2;21267 -1;21123 -1;21154 -2;21274 -1;21295 -1;21341 -2;21381 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04293 P006.1940;17042 P006.1990;17152 P006.1949;17306 P006.1991;17372 P006.1950;19065 P006.1978;19165 P006.1951;19564 P006.1979;19685 P006.1952;19074 P006.1992;19174 P006.1953;19574 P006.1993;19695 P006.1954;20833 P006.1980;20868 P006.1955;20965 P006.1981;21008 P006.1956;20129 P006.1994;20190 P006.1965;20190 P006.1995;20457 P006.1966;21109 P006.1986;21144 P006.1967;21144 P006.1987;21267 P006.1968;21123 P006.1996;21154 P006.2009;21154 P006.2013;21274 P006.2010;21295 P006.1988;21341 P006.1971;21341 P006.1989;21381 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-521261) 67108864, degreeTerms% "00674 1;00676 -1;01618 -1;01831 -1;02921 -1;03441 -2;02976 -1;03599 -1;03758 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00676 P003.1004;01618 P002.0776;01831 P002.0769;02921 P002.0817;03441 P002.0771;02976 P002.0820;03441 P002.0831;03599 P002.0813;03758 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02992
end

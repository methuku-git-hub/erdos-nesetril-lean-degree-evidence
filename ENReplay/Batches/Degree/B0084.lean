module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R002
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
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
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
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
public import ENReplay.Keys.P049
public import ENReplay.Keys.P031

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-223435) 16777216, degreeTerms% "00561 1;00562 -1;02237 -1;02858 -1;02895 -1;03320 -1;03210 -1;03558 -1;03572 -1;03681 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00562 P001.0478;02237 P002.0814;02858 P002.0778;02895 P002.0772;03320 P003.1007;03210 P002.0781;03558 P002.0779;03572 P002.0774;03681 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-799957) 33554432, degreeTerms% "00561 1;00567 -1;01511 -1;01771 -1;02895 -1;03320 -1;02872 -1;03302 -1;03572 -1;03681 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00567 P001.0478;01511 P002.0768;01771 P002.0909;02872 P002.0770;03302 P002.0771;02895 P002.0772;03320 P003.1007;03572 P002.0774;03681 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-547493) 33554432, degreeTerms% "00561 1;00564 -1;02098 -1;02816 -1;03210 -1;03558 -1;02872 -1;03302 -1;03572 -1;03681 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00564 P001.0478;02098 P002.0780;02816 P002.0777;02872 P002.0770;03302 P002.0771;03210 P002.0781;03558 P002.0779;03572 P002.0774;03681 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2395333) 67108864, degreeTerms% "02228 1;02232 -1;05275 -1;06597 -1;07491 -1;09046 -1;08815 -1;09309 -1;12094 -1;12215 -1;09826 -1;12613 -1;10988 -1;13406 -1;13609 -1;13812 -1;14035 -1;14311 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02232 P003.0966;05275 P003.0983;06597 P003.0968;07491 P003.0984;09046 P003.0970;08815 P003.0985;09309 P003.0972;12094 P003.0986;12215 P003.0974;09826 P003.0987;12613 P003.0976;10988 P003.0988;13406 P003.0978;13609 P003.0989;13812 P003.0980;14035 P003.0990;14311 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (6897) 4194304, degreeTerms% "02228 1;02237 -1;04629 -1;06597 -1;06610 -1;09046 -1;06790 -1;09309 -1;09334 -1;12215 -1;12432 -1;12613 -1;12626 -1;13406 -1;13020 -1;13812 -1;13817 -1;14311 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02237 P003.0966;04629 P003.0967;06597 P003.0968;06610 P003.0969;09046 P003.0970;06790 P003.0971;09309 P003.0972;09334 P003.0973;12215 P003.0974;12432 P003.0975;12613 P003.0976;12626 P003.1002;13406 P003.0978;13020 P003.0979;13812 P003.0980;13817 P003.1009;14311 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-26517) 33554432, degreeTerms% "02228 1;02231 -1;05301 -1;07491 -1;06610 -1;09046 -1;08855 -1;12094 -1;09334 -1;12215 -1;09839 -1;10988 -1;12626 -1;13406 -1;13614 -1;14035 -1;13817 -1;14311 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02231 P003.0966;05301 P003.0991;06610 P003.0969;07491 P003.0984;09046 P003.0970;08855 P003.0992;09334 P003.0973;12094 P003.0986;12215 P003.0974;09839 P003.0993;12626 P003.1002;10988 P003.0988;13406 P003.0978;13614 P003.1011;13817 P003.1009;14035 P003.0990;14311 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-405975) 33554432, degreeTerms% "02228 1;02230 -1;05861 -1;08815 -1;06790 -1;09309 -1;08855 -1;12094 -1;09334 -1;12215 -1;12792 -1;13609 -1;13020 -1;13812 -1;13614 -1;14035 -1;13817 -1;14311 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02230 P003.0966;05861 P003.1006;06790 P003.0971;08815 P003.0985;09309 P003.0972;08855 P003.0992;09334 P003.0973;12094 P003.0986;12215 P003.0974;12792 P003.1003;13020 P003.0979;13609 P003.0989;13812 P003.0980;13614 P003.1011;13817 P003.1009;14035 P003.0990;14311 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02228 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2529805) 67108864, degreeTerms% "02228 1;02229 -1;08614 -1;09826 -1;12432 -1;12613 -1;09839 -1;10988 -1;12626 -1;13406 -1;12792 -1;13609 -1;13020 -1;13812 -1;13614 -1;14035 -1;13817 -1;14311 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02229 P003.0966;08614 P003.0997;12432 P003.0975;09826 P003.0987;12613 P003.0976;09839 P003.0993;12626 P003.1002;10988 P003.0988;13406 P003.0978;12792 P003.1003;13020 P003.0979;13609 P003.0989;13812 P003.0980;13614 P003.1011;13817 P003.1009;14035 P003.0990;14311 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1499317) 67108864, degreeTerms% "01465 1;01479 -1;04134 -1;05709 -1;04379 -1;06827 -1;05695 -1;08491 -1;06819 -1;09371 -1;07309 -1;10080 -1;07886 -1;10755 -1;10064 -1;11309 -1;10739 -1;11644 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01479 P002.0776;04134 P002.0782;04379 R003.1004;05695 P002.0784;06819 P002.0785;05709 P002.0786;06827 R003.1005;08491 P002.0788;09371 P002.0789;07309 P002.0790;07886 P002.0791;10064 P002.0792;10739 P002.0793;10080 P002.0794;10755 P002.0795;11309 P002.0796;11644 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-68987) 8388608, degreeTerms% "01465 1;01467 -1;05274 -1;05709 -1;06421 -1;06827 -1;08354 -1;08491 -1;09186 -1;09371 -1;09823 -1;10080 -1;10435 -1;10755 -1;11084 -1;11309 -1;11489 -1;11644 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01467 P002.0776;05274 P002.0816;05709 P002.0786;06421 P002.0800;06827 R003.1005;08354 P002.0808;08491 P002.0788;09186 P002.0801;09371 P002.0789;09823 P002.0812;10080 P002.0794;10435 P002.0804;10755 P002.0795;11084 P002.0810;11309 P002.0796;11489 P002.0805;11644 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-339013) 33554432, degreeTerms% "01465 1;01474 -1;04262 -1;04379 -1;06421 -1;06827 -1;06412 -1;06819 -1;09186 -1;09371 -1;07638 -1;07886 -1;10435 -1;10755 -1;10419 -1;10739 -1;11489 -1;11644 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01474 P002.0776;04262 P002.0798;04379 R003.1004;06412 P002.0799;06819 P002.0785;06421 P002.0800;06827 R003.1005;09186 P002.0801;09371 P002.0789;07638 P002.0802;07886 P002.0791;10419 P002.0803;10739 P002.0793;10435 P002.0804;10755 P002.0795;11489 P002.0805;11644 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-90909) 67108864, degreeTerms% "01465 1;01470 -1;05223 -1;05695 -1;08354 -1;08491 -1;06412 -1;06819 -1;09186 -1;09371 -1;09807 -1;10064 -1;11084 -1;11309 -1;10419 -1;10739 -1;11489 -1;11644 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01470 P002.0776;05223 P002.0807;05695 P002.0784;06412 P002.0799;06819 P002.0785;08354 P002.0808;08491 P002.0788;09186 P002.0801;09371 P002.0789;09807 P002.0809;10064 P002.0792;10419 P002.0803;10739 P002.0793;11084 P002.0810;11309 P002.0796;11489 P002.0805;11644 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01465 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-960307) 33554432, degreeTerms% "01465 1;01466 -1;07110 -1;07309 -1;09823 -1;10080 -1;07638 -1;07886 -1;10435 -1;10755 -1;09807 -1;10064 -1;11084 -1;11309 -1;10419 -1;10739 -1;11489 -1;11644 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01466 P002.0776;07110 P002.0811;07309 P002.0790;07638 P002.0802;07886 P002.0791;09807 P002.0809;10064 P002.0792;10419 P002.0803;10739 P002.0793;09823 P002.0812;10080 P002.0794;10435 P002.0804;10755 P002.0795;11084 P002.0810;11309 P002.0796;11489 P002.0805;11644 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1262631) 67108864, degreeTerms% "05269 1;05275 -1;16312 -1;16979 -1;17082 -1;18569 -1;18165 -1;18894 -1;21998 -1;22622 -1;18301 -1;22274 -1;19227 -1;22845 -1;25706 -1;25932 -1;26229 -1;26929 -1;24198 -1;24259 -1;24805 -1;26484 -1;26577 -1;26698 -1;28212 -1;28977 -1;27567 -1;28380 -1;27881 -1;29048 -1;29183 -1;29327 -1;29471 -1;29640 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05275 R002.0936;16312 R002.0937;16979 R002.0938;17082 R002.0939;18569 R002.0940;18165 R002.0941;18894 R002.0942;21998 R002.0943;22622 R002.0944;18301 R002.0945;22274 R002.0946;19227 R002.0947;22845 R002.0948;25706 R002.0949;25932 R002.0950;26229 R002.0951;26929 R002.0952;24198 R002.0953;24259 R002.0954;24805 R002.0955;26484 R002.0956;26577 R002.0957;26698 R002.0958;28212 R002.0959;28977 R003.0960;27567 R003.0961;28380 R003.0962;27881 R003.0963;29048 R003.0964;29183 R003.0965;29327 R003.0966;29471 R003.0967;29640 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (136115) 67108864, degreeTerms% "05269 1;05274 -1;16457 -1;16979 -1;18412 -1;18569 -1;18498 -1;18894 -1;22554 -1;22622 -1;22110 -1;22274 -1;22756 -1;22845 -1;25876 -1;25932 -1;26851 -1;26929 -1;22266 -1;24259 -1;25819 -1;26484 -1;26142 -1;26698 -1;28931 -1;28977 -1;28314 -1;28380 -1;29005 -1;29048 -1;29249 -1;29327 -1;29549 -1;29640 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05274 R002.0936;16457 R003.0969;16979 R002.0938;18412 R003.0970;18569 R002.0940;18498 R003.0971;18894 R002.0942;22554 R003.0972;22622 R002.0944;22110 R003.0973;22274 R002.0946;22756 R003.0974;22845 R002.0948;25876 R003.0975;25932 R002.0950;26851 R003.0976;26929 R002.0952;22266 R003.0977;24259 R002.0954;25819 R003.0978;26484 R002.0956;26142 R003.0979;26698 R002.0958;28931 R003.0980;28977 R003.0960;28314 R003.0981;28380 R003.0962;29005 R003.0982;29048 R003.0964;29249 R003.0983;29327 R003.0966;29549 R003.0984;29640 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (109311) 8388608, degreeTerms% "05269 1;05273 -1;16877 -1;17082 -1;18412 -1;18569 -1;21868 -1;21998 -1;22554 -1;22622 -1;19055 -1;19227 -1;22756 -1;22845 -1;26163 -1;26229 -1;26851 -1;26929 -1;24651 -1;24805 -1;25819 -1;26484 -1;28146 -1;28212 -1;28931 -1;28977 -1;27815 -1;27881 -1;29005 -1;29048 -1;29393 -1;29471 -1;29549 -1;29640 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05273 R002.0936;16877 R003.0985;17082 R002.0939;18412 R003.0970;18569 R002.0940;21868 R003.0986;21998 R002.0943;22554 R003.0972;22622 R002.0944;19055 R003.0987;19227 R002.0947;22756 R003.0974;22845 R002.0948;26163 R003.0988;26229 R002.0951;26851 R003.0976;26929 R002.0952;24651 R003.0989;24805 R002.0955;25819 R003.0978;26484 R002.0956;28146 R003.0990;28212 R002.0959;28931 R003.0980;28977 R003.0960;27815 R003.0991;27881 R003.0963;29005 R003.0982;29048 R003.0964;29393 R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-412169) 33554432, degreeTerms% "05269 1;05272 -1;17944 -1;18165 -1;18498 -1;18894 -1;21868 -1;21998 -1;22554 -1;22622 -1;25670 -1;25706 -1;25876 -1;25932 -1;26163 -1;26229 -1;26851 -1;26929 -1;26008 -1;26577 -1;26142 -1;26698 -1;28146 -1;28212 -1;28931 -1;28977 -1;29117 -1;29183 -1;29249 -1;29327 -1;29393 -1;29471 -1;29549 -1;29640 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05272 R002.0936;17944 R003.1008;18165 R002.0941;18498 R003.0971;18894 R002.0942;21868 R003.0986;21998 R002.0943;22554 R003.0972;22622 R002.0944;25670 R003.1009;25706 R002.0949;25876 R003.0975;25932 R002.0950;26163 R003.0988;26229 R002.0951;26851 R003.0976;26929 R002.0952;26008 R003.0995;26577 R002.0957;26142 R003.0979;26698 R002.0958;28146 R003.0990;28212 R002.0959;28931 R003.0980;28977 R003.0960;29117 R003.0996;29183 R003.0965;29249 R003.0983;29327 R003.0966;29393 R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3487) 262144, degreeTerms% "05269 1;05271 -1;18121 -1;18301 -1;22110 -1;22274 -1;19055 -1;19227 -1;22756 -1;22845 -1;25670 -1;25706 -1;25876 -1;25932 -1;26163 -1;26229 -1;26851 -1;26929 -1;27512 -1;27567 -1;28314 -1;28380 -1;27815 -1;27881 -1;29005 -1;29048 -1;29117 -1;29183 -1;29249 -1;29327 -1;29393 -1;29471 -1;29549 -1;29640 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05271 R002.0936;18121 R003.0997;18301 R002.0945;22110 R003.0973;22274 R002.0946;19055 R003.0987;19227 R002.0947;22756 R003.0974;22845 R002.0948;25670 R003.1009;25706 R002.0949;25876 R003.0975;25932 R002.0950;26163 R003.0988;26229 R002.0951;26851 R003.0976;26929 R002.0952;27512 R003.0998;27567 R003.0961;28314 R003.0981;28380 R003.0962;27815 R003.0991;27881 R003.0963;29005 R003.0982;29048 R003.0964;29117 R003.0996;29183 R003.0965;29249 R003.0983;29327 R003.0966;29393 R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05269 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1052323) 67108864, degreeTerms% "05269 1;05270 -1;21853 -1;24198 -1;22266 -1;24259 -1;24651 -1;24805 -1;25819 -1;26484 -1;26008 -1;26577 -1;26142 -1;26698 -1;28146 -1;28212 -1;28931 -1;28977 -1;27512 -1;27567 -1;28314 -1;28380 -1;27815 -1;27881 -1;29005 -1;29048 -1;29117 -1;29183 -1;29249 -1;29327 -1;29393 -1;29471 -1;29549 -1;29640 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05270 R002.0936;21853 R003.0999;24198 R002.0953;22266 R003.0977;24259 R002.0954;24651 R003.0989;24805 R002.0955;25819 R003.0978;26484 R002.0956;26008 R003.0995;26577 R002.0957;26142 R003.0979;26698 R002.0958;28146 R003.0990;28212 R002.0959;28931 R003.0980;28977 R003.0960;27512 R003.0998;27567 R003.0961;28314 R003.0981;28380 R003.0962;27815 R003.0991;27881 R003.0963;29005 R003.0982;29048 R003.0964;29117 R003.0996;29183 R003.0965;29249 R003.0983;29327 R003.0966;29393 R003.0992;29471 R003.0967;29549 R003.0984;29640 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (50583) 67108864, degreeTerms% "01486 1;01496 -1;04141 -1;05716 -1;04385 -1;06833 -1;05714 -1;08496 -1;06832 -1;09378 -1;07303 -1;10073 -1;07880 -1;10748 -1;10071 -1;11316 -1;10746 -1;11651 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01496 P002.0776;04141 P002.0782;04385 R003.1004;05714 P002.0784;06832 P002.0785;05716 P002.0786;06833 R003.1005;08496 P002.0788;09378 P002.0789;07303 P002.0790;07880 P002.0791;10071 P002.0792;10746 P002.0793;10073 P002.0794;10748 P002.0795;11316 P002.0796;11651 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (14403) 16777216, degreeTerms% "01486 1;01488 -1;05281 -1;05716 -1;06428 -1;06833 -1;08402 -1;08496 -1;09193 -1;09378 -1;09816 -1;10073 -1;10428 -1;10748 -1;11091 -1;11316 -1;11496 -1;11651 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01488 P002.0776;05281 P002.0816;05716 P002.0786;06428 P002.0800;06833 R003.1005;08402 P002.0808;08496 P002.0788;09193 P002.0801;09378 P002.0789;09816 P002.0812;10073 P002.0794;10428 P002.0804;10748 P002.0795;11091 P002.0810;11316 P002.0796;11496 P002.0805;11651 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-104957) 8388608, degreeTerms% "01486 1;01492 -1;04269 -1;04385 -1;06428 -1;06833 -1;06426 -1;06832 -1;09193 -1;09378 -1;07632 -1;07880 -1;10428 -1;10748 -1;10426 -1;10746 -1;11496 -1;11651 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01492 P002.0776;04269 P002.0798;04385 R003.1004;06426 P002.0799;06832 P002.0785;06428 P002.0800;06833 R003.1005;09193 P002.0801;09378 P002.0789;07632 P002.0802;07880 P002.0791;10426 P002.0803;10746 P002.0793;10428 P002.0804;10748 P002.0795;11496 P002.0805;11651 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-773241) 67108864, degreeTerms% "01486 1;01489 -1;05279 -1;05714 -1;08402 -1;08496 -1;06426 -1;06832 -1;09193 -1;09378 -1;09814 -1;10071 -1;11091 -1;11316 -1;10426 -1;10746 -1;11496 -1;11651 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01489 P002.0776;05279 P002.0807;05714 P002.0784;06426 P002.0799;06832 P002.0785;08402 P002.0808;08496 P002.0788;09193 P002.0801;09378 P002.0789;09814 P002.0809;10071 P002.0792;10426 P002.0803;10746 P002.0793;11091 P002.0810;11316 P002.0796;11496 P002.0805;11651 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01486 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-712295) 67108864, degreeTerms% "01486 1;01487 -1;07104 -1;07303 -1;09816 -1;10073 -1;07632 -1;07880 -1;10428 -1;10748 -1;09814 -1;10071 -1;11091 -1;11316 -1;10426 -1;10746 -1;11496 -1;11651 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01487 P002.0776;07104 P002.0811;07303 P002.0790;07632 P002.0802;07880 P002.0791;09814 P002.0809;10071 P002.0792;10426 P002.0803;10746 P002.0793;09816 P002.0812;10073 P002.0794;10428 P002.0804;10748 P002.0795;11091 P002.0810;11316 P002.0796;11496 P002.0805;11651 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (529121) 33554432, degreeTerms% "05276 1;05282 -1;16313 -1;16981 -1;17083 -1;18570 -1;18174 -1;18901 -1;21999 -1;22623 -1;18302 -1;22275 -1;19228 -1;22846 -1;25707 -1;25933 -1;26230 -1;26930 -1;24197 -1;24258 -1;24804 -1;26483 -1;26583 -1;26704 -1;28213 -1;28978 -1;27568 -1;28381 -1;27882 -1;29049 -1;29184 -1;29328 -1;29472 -1;29641 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05282 R002.0936;16313 R002.0937;16981 R002.0938;17083 R002.0939;18570 R002.0940;18174 R002.0941;18901 R002.0942;21999 R002.0943;22623 R002.0944;18302 R002.0945;22275 R002.0946;19228 R002.0947;22846 R002.0948;25707 R003.1006;25933 R003.1007;26230 R002.0951;26930 R002.0952;24197 R002.0953;24258 R002.0954;24804 R002.0955;26483 R002.0956;26583 R002.0957;26704 R002.0958;28213 R002.0959;28978 R003.0960;27568 R003.0961;28381 R003.0962;27882 R003.0963;29049 R003.0964;29184 R003.0965;29328 R003.0966;29472 R003.0967;29641 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-693747) 67108864, degreeTerms% "05276 1;05281 -1;16458 -1;16981 -1;18413 -1;18570 -1;18503 -1;18901 -1;22555 -1;22623 -1;22111 -1;22275 -1;22757 -1;22846 -1;25885 -1;25933 -1;26852 -1;26930 -1;22258 -1;24258 -1;25818 -1;26483 -1;26147 -1;26704 -1;28932 -1;28978 -1;28315 -1;28381 -1;29006 -1;29049 -1;29250 -1;29328 -1;29550 -1;29641 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05281 R002.0936;16458 R003.0969;16981 R002.0938;18413 R003.0970;18570 R002.0940;18503 R003.0971;18901 R002.0942;22555 R003.0972;22623 R002.0944;22111 R003.0973;22275 R002.0946;22757 R003.0974;22846 R002.0948;25885 R003.0975;25933 R003.1007;26852 R003.0976;26930 R002.0952;22258 R003.0977;24258 R002.0954;25818 R003.0978;26483 R002.0956;26147 R003.0979;26704 R002.0958;28932 R003.0980;28978 R003.0960;28315 R003.0981;28381 R003.0962;29006 R003.0982;29049 R003.0964;29250 R003.0983;29328 R003.0966;29550 R003.0984;29641 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (67425) 8388608, degreeTerms% "05276 1;05280 -1;16878 -1;17083 -1;18413 -1;18570 -1;21869 -1;21999 -1;22555 -1;22623 -1;19056 -1;19228 -1;22757 -1;22846 -1;26164 -1;26230 -1;26852 -1;26930 -1;24650 -1;24804 -1;25818 -1;26483 -1;28147 -1;28213 -1;28932 -1;28978 -1;27816 -1;27882 -1;29006 -1;29049 -1;29394 -1;29472 -1;29550 -1;29641 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05280 R002.0936;16878 R003.0985;17083 R002.0939;18413 R003.0970;18570 R002.0940;21869 R003.0986;21999 R002.0943;22555 R003.0972;22623 R002.0944;19056 R003.0987;19228 R002.0947;22757 R003.0974;22846 R002.0948;26164 R003.0988;26230 R002.0951;26852 R003.0976;26930 R002.0952;24650 R003.0989;24804 R002.0955;25818 R003.0978;26483 R002.0956;28147 R003.0990;28213 R002.0959;28932 R003.0980;28978 R003.0960;27816 R003.0991;27882 R003.0963;29006 R003.0982;29049 R003.0964;29394 R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-122557) 8388608, degreeTerms% "05276 1;05279 -1;17951 -1;18174 -1;18503 -1;18901 -1;21869 -1;21999 -1;22555 -1;22623 -1;25678 -1;25707 -1;25885 -1;25933 -1;26164 -1;26230 -1;26852 -1;26930 -1;26013 -1;26583 -1;26147 -1;26704 -1;28147 -1;28213 -1;28932 -1;28978 -1;29118 -1;29184 -1;29250 -1;29328 -1;29394 -1;29472 -1;29550 -1;29641 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05279 R002.0936;17951 R003.0993;18174 R002.0941;18503 R003.0971;18901 R002.0942;21869 R003.0986;21999 R002.0943;22555 R003.0972;22623 R002.0944;25678 R003.0994;25707 R003.1006;25885 R003.0975;25933 R003.1007;26164 R003.0988;26230 R002.0951;26852 R003.0976;26930 R002.0952;26013 R003.0995;26583 R002.0957;26147 R003.0979;26704 R002.0958;28147 R003.0990;28213 R002.0959;28932 R003.0980;28978 R003.0960;29118 R003.0996;29184 R003.0965;29250 R003.0983;29328 R003.0966;29394 R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-80239) 8388608, degreeTerms% "05276 1;05278 -1;18122 -1;18302 -1;22111 -1;22275 -1;19056 -1;19228 -1;22757 -1;22846 -1;25678 -1;25707 -1;25885 -1;25933 -1;26164 -1;26230 -1;26852 -1;26930 -1;27513 -1;27568 -1;28315 -1;28381 -1;27816 -1;27882 -1;29006 -1;29049 -1;29118 -1;29184 -1;29250 -1;29328 -1;29394 -1;29472 -1;29550 -1;29641 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05278 R002.0936;18122 R003.0997;18302 R002.0945;22111 R003.0973;22275 R002.0946;19056 R003.0987;19228 R002.0947;22757 R003.0974;22846 R002.0948;25678 R003.0994;25707 R003.1006;25885 R003.0975;25933 R003.1007;26164 R003.0988;26230 R002.0951;26852 R003.0976;26930 R002.0952;27513 R003.0998;27568 R003.0961;28315 R003.0981;28381 R003.0962;27816 R003.0991;27882 R003.0963;29006 R003.0982;29049 R003.0964;29118 R003.0996;29184 R003.0965;29250 R003.0983;29328 R003.0966;29394 R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05276 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-179015) 67108864, degreeTerms% "05276 1;05277 -1;21845 -1;24197 -1;22258 -1;24258 -1;24650 -1;24804 -1;25818 -1;26483 -1;26013 -1;26583 -1;26147 -1;26704 -1;28147 -1;28213 -1;28932 -1;28978 -1;27513 -1;27568 -1;28315 -1;28381 -1;27816 -1;27882 -1;29006 -1;29049 -1;29118 -1;29184 -1;29250 -1;29328 -1;29394 -1;29472 -1;29550 -1;29641 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05277 R002.0936;21845 R003.0999;24197 R002.0953;22258 R003.0977;24258 R002.0954;24650 R003.0989;24804 R002.0955;25818 R003.0978;26483 R002.0956;26013 R003.0995;26583 R002.0957;26147 R003.0979;26704 R002.0958;28147 R003.0990;28213 R002.0959;28932 R003.0980;28978 R003.0960;27513 R003.0998;27568 R003.0961;28315 R003.0981;28381 R003.0962;27816 R003.0991;27882 R003.0963;29006 R003.0982;29049 R003.0964;29118 R003.0996;29184 R003.0965;29250 R003.0983;29328 R003.0966;29394 R003.0992;29472 R003.0967;29550 R003.0984;29641 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-143321) 33554432, degreeTerms% "00553 1;00558 -1;01517 -1;02879 -1;01768 -1;03299 -1;02898 -1;03578 -1;03315 -1;03677 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00558 P001.0478;01517 P002.0768;01768 P002.0769;02879 P002.0770;03299 P002.0771;02898 P002.0772;03315 P002.0773;03578 P002.0774;03677 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-732593) 67108864, degreeTerms% "00553 1;00555 -1;02104 -1;02879 -1;02814 -1;03299 -1;03214 -1;03578 -1;03556 -1;03677 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00555 P001.0478;02104 P002.0780;02814 P002.0777;02879 P002.0770;03299 P002.0771;03214 P002.0781;03556 P002.0813;03578 P002.0774;03677 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-299299) 16777216, degreeTerms% "00553 1;00568 -1;01475 -1;01768 -1;02814 -1;03299 -1;02851 -1;03315 -1;03556 -1;03677 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00568 P001.0478;01475 P002.0776;01768 P002.0769;02814 P002.0777;03299 P002.0771;02851 P002.0778;03315 P002.0773;03556 P002.0813;03677 P002.0775"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00553 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-8665685) 67108864, degreeTerms% "00553 1;00554 -1;02226 -1;02898 -1;03214 -1;03578 -1;02851 -1;03315 -1;03556 -1;03677 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00554 P001.0478;02226 P002.0814;02851 P002.0778;02898 P002.0772;03315 P002.0773;03214 P002.0781;03556 P002.0813;03578 P002.0774;03677 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-295307) 67108864, degreeTerms% "02092 1;02095 -1;05289 -1;06485 -1;07483 -1;08939 -1;08738 -1;09249 -1;12039 -1;12159 -1;09833 -1;12620 -1;10981 -1;13399 -1;13556 -1;13759 -1;13988 -1;14264 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02095 P003.0966;05289 P003.0991;06485 P003.0969;07483 P003.0984;08939 P003.0970;08738 P003.0992;09249 P003.0973;12039 P003.0986;12159 P003.0974;09833 P003.0993;12620 P003.1002;10981 P003.0988;13399 P003.0978;13556 P003.0994;13759 P003.0981;13988 P003.0990;14264 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-160029) 8388608, degreeTerms% "02092 1;02104 -1;04581 -1;06485 -1;06435 -1;08939 -1;06706 -1;09249 -1;09206 -1;12159 -1;12392 -1;12620 -1;12598 -1;13399 -1;12924 -1;13759 -1;13710 -1;14264 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02104 P003.0966;04581 P003.0967;06435 P003.0968;06485 P003.0969;08939 P003.0970;06706 P003.0971;09206 P003.0972;09249 P003.0973;12159 P003.0974;12392 P003.0975;12598 P003.0976;12620 P003.1002;13399 P003.0978;12924 P003.0979;13710 P003.0980;13759 P003.0981;14264 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (87813) 67108864, degreeTerms% "02092 1;02099 -1;05224 -1;07483 -1;06435 -1;08939 -1;08687 -1;12039 -1;09206 -1;12159 -1;09811 -1;10981 -1;12598 -1;13399 -1;13507 -1;13988 -1;13710 -1;14264 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02099 P003.0966;05224 P003.0983;06435 P003.0968;07483 P003.0984;08939 P003.0970;08687 P003.0985;09206 P003.0972;12039 P003.0986;12159 P003.0974;09811 P003.0987;12598 P003.0976;10981 P003.0988;13399 P003.0978;13507 P003.0989;13710 P003.0980;13988 P003.0990;14264 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-133891) 33554432, degreeTerms% "02092 1;02094 -1;05860 -1;08738 -1;06706 -1;09249 -1;08687 -1;12039 -1;09206 -1;12159 -1;12791 -1;13556 -1;12924 -1;13759 -1;13507 -1;13988 -1;13710 -1;14264 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02094 P003.0966;05860 P003.0995;06706 P003.0971;08687 P003.0985;09206 P003.0972;08738 P003.0992;09249 P003.0973;12039 P003.0986;12159 P003.0974;12791 P003.0996;12924 P003.0979;13507 P003.0989;13710 P003.0980;13556 P003.0994;13759 P003.0981;13988 P003.0990;14264 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02092 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-21385) 8388608, degreeTerms% "02092 1;02093 -1;08606 -1;09833 -1;12392 -1;12620 -1;09811 -1;10981 -1;12598 -1;13399 -1;12791 -1;13556 -1;12924 -1;13759 -1;13507 -1;13988 -1;13710 -1;14264 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02093 P003.0966;08606 P003.0997;12392 P003.0975;09811 P003.0987;12598 P003.0976;09833 P003.0993;12620 P003.1002;10981 P003.0988;13399 P003.0978;12791 P003.0996;12924 P003.0979;13507 P003.0989;13710 P003.0980;13556 P003.0994;13759 P003.0981;13988 P003.0990;14264 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-683977) 33554432, degreeTerms% "01505 1;01517 -1;04147 -1;05723 -1;04391 -1;06840 -1;05728 -1;08503 -1;06845 -1;09391 -1;07316 -1;10087 -1;07900 -1;10769 -1;10092 -1;11336 -1;10774 -1;11676 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01517 P002.0776;04147 P002.0782;04391 P002.0783;05723 P002.0784;06840 P002.0785;05728 P002.0786;06845 P002.0787;08503 P002.0788;09391 P002.0789;07316 P002.0790;07900 P002.0791;10087 P002.0792;10769 P002.0793;10092 P002.0794;10774 P002.0795;11336 P002.0796;11676 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-901467) 67108864, degreeTerms% "01505 1;01508 -1;05288 -1;05723 -1;06435 -1;06840 -1;08409 -1;08503 -1;09206 -1;09391 -1;09830 -1;10087 -1;10449 -1;10769 -1;11111 -1;11336 -1;11521 -1;11676 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01508 P002.0776;05288 P002.0807;05723 P002.0784;06435 P002.0799;06840 P002.0785;08409 P002.0808;08503 P002.0788;09206 P002.0801;09391 P002.0789;09830 P002.0809;10087 P002.0792;10449 P002.0803;10769 P002.0793;11111 P002.0810;11336 P002.0796;11521 P002.0805;11676 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (56941) 4194304, degreeTerms% "01505 1;01512 -1;04263 -1;04391 -1;06435 -1;06840 -1;06447 -1;06845 -1;09206 -1;09391 -1;07639 -1;07900 -1;10449 -1;10769 -1;10454 -1;10774 -1;11521 -1;11676 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01512 P002.0776;04263 P002.0818;04391 P002.0783;06435 P002.0799;06840 P002.0785;06447 P002.0800;06845 P002.0787;09206 P002.0801;09391 P002.0789;07639 P002.0819;07900 P002.0791;10449 P002.0803;10769 P002.0793;10454 P002.0804;10774 P002.0795;11521 P002.0805;11676 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (141223) 8388608, degreeTerms% "01505 1;01507 -1;05300 -1;05728 -1;08409 -1;08503 -1;06447 -1;06845 -1;09206 -1;09391 -1;09835 -1;10092 -1;11111 -1;11336 -1;10454 -1;10774 -1;11521 -1;11676 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01507 P002.0776;05300 P002.0816;05728 P002.0786;06447 P002.0800;06845 P002.0787;08409 P002.0808;08503 P002.0788;09206 P002.0801;09391 P002.0789;09835 P002.0812;10092 P002.0794;10454 P002.0804;10774 P002.0795;11111 P002.0810;11336 P002.0796;11521 P002.0805;11676 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01505 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-155249) 67108864, degreeTerms% "01505 1;01506 -1;07118 -1;07316 -1;09830 -1;10087 -1;07639 -1;07900 -1;10449 -1;10769 -1;09835 -1;10092 -1;11111 -1;11336 -1;10454 -1;10774 -1;11521 -1;11676 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01506 P002.0776;07118 P002.0811;07316 P002.0790;07639 P002.0819;07900 P002.0791;09830 P002.0809;10087 P002.0792;10449 P002.0803;10769 P002.0793;09835 P002.0812;10092 P002.0794;10454 P002.0804;10774 P002.0795;11111 P002.0810;11336 P002.0796;11521 P002.0805;11676 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (7551) 8388608, degreeTerms% "05283 1;05289 -1;16314 -1;16982 -1;17084 -1;18571 -1;18175 -1;18902 -1;22000 -1;22624 -1;18303 -1;22276 -1;19229 -1;22847 -1;25710 -1;25937 -1;26234 -1;26935 -1;24185 -1;24246 -1;24806 -1;26469 -1;26556 -1;26677 -1;28217 -1;28982 -1;27571 -1;28385 -1;27886 -1;29054 -1;29185 -1;29329 -1;29473 -1;29642 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05289 R002.0936;16314 R002.0937;16982 R002.0938;17084 R002.0939;18571 R002.0940;18175 R002.0941;18902 R002.0942;22000 R002.0943;22624 R002.0944;18303 R002.0945;22276 R002.0946;19229 R002.0947;22847 R002.0948;25710 R003.1006;25937 R003.1007;26234 R002.0951;26935 R002.0952;24185 R002.0953;24246 R002.0954;24806 R002.0955;26469 R002.0956;26556 R002.0957;26677 R002.0958;28217 R002.0959;28982 R003.0960;27571 R003.0961;28385 R003.0962;27886 R003.0963;29054 R003.0964;29185 R003.0965;29329 R003.0966;29473 R003.0967;29642 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-146451) 33554432, degreeTerms% "05283 1;05288 -1;16446 -1;16982 -1;18414 -1;18571 -1;18480 -1;18902 -1;22556 -1;22624 -1;22112 -1;22276 -1;22758 -1;22847 -1;25887 -1;25937 -1;26857 -1;26935 -1;22240 -1;24246 -1;25796 -1;26469 -1;26129 -1;26677 -1;28936 -1;28982 -1;28319 -1;28385 -1;29011 -1;29054 -1;29251 -1;29329 -1;29551 -1;29642 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05288 R002.0936;16446 R003.0969;16982 R002.0938;18414 R003.0970;18571 R002.0940;18480 R003.0971;18902 R002.0942;22556 R003.0972;22624 R002.0944;22112 R003.0973;22276 R002.0946;22758 R003.0974;22847 R002.0948;25887 R003.0975;25937 R003.1007;26857 R003.0976;26935 R002.0952;22240 R003.0977;24246 R002.0954;25796 R003.0978;26469 R002.0956;26129 R003.0979;26677 R002.0958;28936 R003.0980;28982 R003.0960;28319 R003.0981;28385 R003.0962;29011 R003.0982;29054 R003.0964;29251 R003.0983;29329 R003.0966;29551 R003.0984;29642 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-100811) 33554432, degreeTerms% "05283 1;05287 -1;16876 -1;17084 -1;18414 -1;18571 -1;21870 -1;22000 -1;22556 -1;22624 -1;19057 -1;19229 -1;22758 -1;22847 -1;26168 -1;26234 -1;26857 -1;26935 -1;24649 -1;24806 -1;25796 -1;26469 -1;28151 -1;28217 -1;28936 -1;28982 -1;27820 -1;27886 -1;29011 -1;29054 -1;29395 -1;29473 -1;29551 -1;29642 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05287 R002.0936;16876 R003.1010;17084 R002.0939;18414 R003.0970;18571 R002.0940;21870 R003.0986;22000 R002.0943;22556 R003.0972;22624 R002.0944;19057 R003.0987;19229 R002.0947;22758 R003.0974;22847 R002.0948;26168 R003.0988;26234 R002.0951;26857 R003.0976;26935 R002.0952;24649 R003.1011;24806 R002.0955;25796 R003.0978;26469 R002.0956;28151 R003.0990;28217 R002.0959;28936 R003.0980;28982 R003.0960;27820 R003.0991;27886 R003.0963;29011 R003.0982;29054 R003.0964;29395 R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-912969) 67108864, degreeTerms% "05283 1;05286 -1;17952 -1;18175 -1;18480 -1;18902 -1;21870 -1;22000 -1;22556 -1;22624 -1;25679 -1;25710 -1;25887 -1;25937 -1;26168 -1;26234 -1;26857 -1;26935 -1;25995 -1;26556 -1;26129 -1;26677 -1;28151 -1;28217 -1;28936 -1;28982 -1;29119 -1;29185 -1;29251 -1;29329 -1;29395 -1;29473 -1;29551 -1;29642 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05286 R002.0936;17952 R003.0993;18175 R002.0941;18480 R003.0971;18902 R002.0942;21870 R003.0986;22000 R002.0943;22556 R003.0972;22624 R002.0944;25679 R003.0994;25710 R003.1006;25887 R003.0975;25937 R003.1007;26168 R003.0988;26234 R002.0951;26857 R003.0976;26935 R002.0952;25995 R003.0995;26556 R002.0957;26129 R003.0979;26677 R002.0958;28151 R003.0990;28217 R002.0959;28936 R003.0980;28982 R003.0960;29119 R003.0996;29185 R003.0965;29251 R003.0983;29329 R003.0966;29395 R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows05408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-277781) 67108864, degreeTerms% "05283 1;05285 -1;18125 -1;18303 -1;22112 -1;22276 -1;19057 -1;19229 -1;22758 -1;22847 -1;25679 -1;25710 -1;25887 -1;25937 -1;26168 -1;26234 -1;26857 -1;26935 -1;27516 -1;27571 -1;28319 -1;28385 -1;27820 -1;27886 -1;29011 -1;29054 -1;29119 -1;29185 -1;29251 -1;29329 -1;29395 -1;29473 -1;29551 -1;29642 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05285 R002.0936;18125 R003.0997;18303 R002.0945;22112 R003.0973;22276 R002.0946;19057 R003.0987;19229 R002.0947;22758 R003.0974;22847 R002.0948;25679 R003.0994;25710 R003.1006;25887 R003.0975;25937 R003.1007;26168 R003.0988;26234 R002.0951;26857 R003.0976;26935 R002.0952;27516 R003.0998;27571 R003.0961;28319 R003.0981;28385 R003.0962;27820 R003.0991;27886 R003.0963;29011 R003.0982;29054 R003.0964;29119 R003.0996;29185 R003.0965;29251 R003.0983;29329 R003.0966;29395 R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05283 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-510561) 67108864, degreeTerms% "05283 1;05284 -1;21834 -1;24185 -1;22240 -1;24246 -1;24649 -1;24806 -1;25796 -1;26469 -1;25995 -1;26556 -1;26129 -1;26677 -1;28151 -1;28217 -1;28936 -1;28982 -1;27516 -1;27571 -1;28319 -1;28385 -1;27820 -1;27886 -1;29011 -1;29054 -1;29119 -1;29185 -1;29251 -1;29329 -1;29395 -1;29473 -1;29551 -1;29642 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05284 R002.0936;21834 R003.0999;24185 R002.0953;22240 R003.0977;24246 R002.0954;24649 R003.1011;24806 R002.0955;25796 R003.0978;26469 R002.0956;25995 R003.0995;26556 R002.0957;26129 R003.0979;26677 R002.0958;28151 R003.0990;28217 R002.0959;28936 R003.0980;28982 R003.0960;27516 R003.0998;27571 R003.0961;28319 R003.0981;28385 R003.0962;27820 R003.0991;27886 R003.0963;29011 R003.0982;29054 R003.0964;29119 R003.0996;29185 R003.0965;29251 R003.0983;29329 R003.0966;29395 R003.0992;29473 R003.0967;29551 R003.0984;29642 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-956461) 67108864, degreeTerms% "02171 1;02174 -1;05296 -1;06562 -1;07496 -1;09012 -1;08780 -1;09289 -1;12070 -1;12190 -1;09847 -1;12638 -1;10994 -1;13415 -1;13589 -1;13792 -1;14015 -1;14291 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02174 P003.0966;05296 P003.0991;06562 P003.0969;07496 P003.0984;09012 P003.0970;08780 P003.0992;09289 P003.0973;12070 P003.0986;12190 P003.0974;09847 P003.0993;12638 P003.1002;10994 P003.0988;13415 P003.0978;13589 P003.0994;13792 P003.0981;14015 P003.0990;14291 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-268193) 33554432, degreeTerms% "02171 1;02179 -1;04611 -1;06562 -1;06561 -1;09012 -1;06763 -1;09289 -1;09287 -1;12190 -1;12362 -1;12638 -1;12637 -1;13415 -1;12956 -1;13792 -1;13790 -1;14291 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02179 P003.0966;04611 P003.0967;06561 P003.0968;06562 P003.0969;09012 P003.0970;06763 P003.0971;09287 P003.0972;09289 P003.0973;12190 P003.0974;12362 P003.0975;12637 P003.0976;12638 P003.1002;13415 P003.0978;12956 P003.0979;13790 P003.0980;13792 P003.0981;14291 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2046863) 67108864, degreeTerms% "02171 1;02175 -1;05294 -1;07496 -1;06561 -1;09012 -1;08778 -1;12070 -1;09287 -1;12190 -1;09846 -1;10994 -1;12637 -1;13415 -1;13587 -1;14015 -1;13790 -1;14291 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02175 P003.0966;05294 P003.0983;06561 P003.0968;07496 P003.0984;09012 P003.0970;08778 P003.0985;09287 P003.0972;12070 P003.0986;12190 P003.0974;09846 P003.0987;12637 P003.0976;10994 P003.0988;13415 P003.0978;13587 P003.0989;13790 P003.0980;14015 P003.0990;14291 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3117087) 67108864, degreeTerms% "02171 1;02173 -1;05877 -1;08780 -1;06763 -1;09289 -1;08778 -1;12070 -1;09287 -1;12190 -1;12814 -1;13589 -1;12956 -1;13792 -1;13587 -1;14015 -1;13790 -1;14291 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02173 P003.0966;05877 P003.0995;06763 P003.0971;08778 P003.0985;09287 P003.0972;08780 P003.0992;09289 P003.0973;12070 P003.0986;12190 P003.0974;12814 P003.0996;12956 P003.0979;13587 P003.0989;13790 P003.0980;13589 P003.0994;13792 P003.0981;14015 P003.0990;14291 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02171 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1630545) 67108864, degreeTerms% "02171 1;02172 -1;08554 -1;09847 -1;12362 -1;12638 -1;09846 -1;10994 -1;12637 -1;13415 -1;12814 -1;13589 -1;12956 -1;13792 -1;13587 -1;14015 -1;13790 -1;14291 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02172 P003.0966;08554 P003.0997;12362 P003.0975;09846 P003.0987;12637 P003.0976;09847 P003.0993;12638 P003.1002;10994 P003.0988;13415 P003.0978;12814 P003.0996;12956 P003.0979;13587 P003.0989;13790 P003.0980;13589 P003.0994;13792 P003.0981;14015 P003.0990;14291 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-12861) 33554432, degreeTerms% "05290 1;05296 -1;16315 -1;16984 -1;17086 -1;18573 -1;18176 -1;18904 -1;22001 -1;22626 -1;18305 -1;22279 -1;19231 -1;22850 -1;25711 -1;25938 -1;26236 -1;26936 -1;24191 -1;24253 -1;24809 -1;26477 -1;26564 -1;26685 -1;28218 -1;28983 -1;27573 -1;28387 -1;27888 -1;29056 -1;29186 -1;29330 -1;29474 -1;29643 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05296 R002.0936;16315 R002.0937;16984 R002.0938;17086 R002.0939;18573 R002.0940;18176 R002.0941;18904 R002.0942;22001 R002.0943;22626 R002.0944;18305 R002.0945;22279 R002.0946;19231 R002.0947;22850 R002.0948;25711 R003.1006;25938 R003.1007;26236 R002.0951;26936 R002.0952;24191 R002.0953;24253 R002.0954;24809 R002.0955;26477 R002.0956;26564 R002.0957;26685 R002.0958;28218 R002.0959;28983 R003.0960;27573 R003.0961;28387 R003.0962;27888 R003.0963;29056 R003.0964;29186 R003.0965;29330 R003.0966;29474 R003.0967;29643 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (70521) 8388608, degreeTerms% "05290 1;05295 -1;16452 -1;16984 -1;18416 -1;18573 -1;18493 -1;18904 -1;22558 -1;22626 -1;22114 -1;22279 -1;22762 -1;22850 -1;25888 -1;25938 -1;26858 -1;26936 -1;22253 -1;24253 -1;25811 -1;26477 -1;26136 -1;26685 -1;28937 -1;28983 -1;28321 -1;28387 -1;29013 -1;29056 -1;29252 -1;29330 -1;29552 -1;29643 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05295 R002.0936;16452 R003.0969;16984 R002.0938;18416 R003.0970;18573 R002.0940;18493 R003.0971;18904 R002.0942;22558 R003.0972;22626 R002.0944;22114 R003.0973;22279 R002.0946;22762 R003.0974;22850 R002.0948;25888 R003.0975;25938 R003.1007;26858 R003.0976;26936 R002.0952;22253 R003.0977;24253 R002.0954;25811 R003.0978;26477 R002.0956;26136 R003.0979;26685 R002.0958;28937 R003.0980;28983 R003.0960;28321 R003.0981;28387 R003.0962;29013 R003.0982;29056 R003.0964;29252 R003.0983;29330 R003.0966;29552 R003.0984;29643 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-910779) 67108864, degreeTerms% "05290 1;05294 -1;16879 -1;17086 -1;18416 -1;18573 -1;21871 -1;22001 -1;22558 -1;22626 -1;19060 -1;19231 -1;22762 -1;22850 -1;26170 -1;26236 -1;26858 -1;26936 -1;24652 -1;24809 -1;25811 -1;26477 -1;28152 -1;28218 -1;28937 -1;28983 -1;27822 -1;27888 -1;29013 -1;29056 -1;29396 -1;29474 -1;29552 -1;29643 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05294 R002.0936;16879 R003.0985;17086 R002.0939;18416 R003.0970;18573 R002.0940;21871 R003.0986;22001 R002.0943;22558 R003.0972;22626 R002.0944;19060 R003.0987;19231 R002.0947;22762 R003.0974;22850 R002.0948;26170 R003.0988;26236 R002.0951;26858 R003.0976;26936 R002.0952;24652 R003.0989;24809 R002.0955;25811 R003.0978;26477 R002.0956;28152 R003.0990;28218 R002.0959;28937 R003.0980;28983 R003.0960;27822 R003.0991;27888 R003.0963;29013 R003.0982;29056 R003.0964;29396 R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-41459) 16777216, degreeTerms% "05290 1;05293 -1;17953 -1;18176 -1;18493 -1;18904 -1;21871 -1;22001 -1;22558 -1;22626 -1;25680 -1;25711 -1;25888 -1;25938 -1;26170 -1;26236 -1;26858 -1;26936 -1;26002 -1;26564 -1;26136 -1;26685 -1;28152 -1;28218 -1;28937 -1;28983 -1;29120 -1;29186 -1;29252 -1;29330 -1;29396 -1;29474 -1;29552 -1;29643 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05293 R002.0936;17953 R003.0993;18176 R002.0941;18493 R003.0971;18904 R002.0942;21871 R003.0986;22001 R002.0943;22558 R003.0972;22626 R002.0944;25680 R003.0994;25711 R003.1006;25888 R003.0975;25938 R003.1007;26170 R003.0988;26236 R002.0951;26858 R003.0976;26936 R002.0952;26002 R003.0995;26564 R002.0957;26136 R003.0979;26685 R002.0958;28152 R003.0990;28218 R002.0959;28937 R003.0980;28983 R003.0960;29120 R003.0996;29186 R003.0965;29252 R003.0983;29330 R003.0966;29396 R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-168209) 16777216, degreeTerms% "05290 1;05292 -1;18123 -1;18305 -1;22114 -1;22279 -1;19060 -1;19231 -1;22762 -1;22850 -1;25680 -1;25711 -1;25888 -1;25938 -1;26170 -1;26236 -1;26858 -1;26936 -1;27518 -1;27573 -1;28321 -1;28387 -1;27822 -1;27888 -1;29013 -1;29056 -1;29120 -1;29186 -1;29252 -1;29330 -1;29396 -1;29474 -1;29552 -1;29643 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05292 R002.0936;18123 R003.0997;18305 R002.0945;22114 R003.0973;22279 R002.0946;19060 R003.0987;19231 R002.0947;22762 R003.0974;22850 R002.0948;25680 R003.0994;25711 R003.1006;25888 R003.0975;25938 R003.1007;26170 R003.0988;26236 R002.0951;26858 R003.0976;26936 R002.0952;27518 R003.0998;27573 R003.0961;28321 R003.0981;28387 R003.0962;27822 R003.0991;27888 R003.0963;29013 R003.0982;29056 R003.0964;29120 R003.0996;29186 R003.0965;29252 R003.0983;29330 R003.0966;29396 R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05290 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1019535) 67108864, degreeTerms% "05290 1;05291 -1;21840 -1;24191 -1;22253 -1;24253 -1;24652 -1;24809 -1;25811 -1;26477 -1;26002 -1;26564 -1;26136 -1;26685 -1;28152 -1;28218 -1;28937 -1;28983 -1;27518 -1;27573 -1;28321 -1;28387 -1;27822 -1;27888 -1;29013 -1;29056 -1;29120 -1;29186 -1;29252 -1;29330 -1;29396 -1;29474 -1;29552 -1;29643 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05291 R002.0936;21840 R003.0999;24191 R002.0953;22253 R003.0977;24253 R002.0954;24652 R003.0989;24809 R002.0955;25811 R003.0978;26477 R002.0956;26002 R003.0995;26564 R002.0957;26136 R003.0979;26685 R002.0958;28152 R003.0990;28218 R002.0959;28937 R003.0980;28983 R003.0960;27518 R003.0998;27573 R003.0961;28321 R003.0981;28387 R003.0962;27822 R003.0991;27888 R003.0963;29013 R003.0982;29056 R003.0964;29120 R003.0996;29186 R003.0965;29252 R003.0983;29330 R003.0966;29396 R003.0992;29474 R003.0967;29552 R003.0984;29643 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-81877) 8388608, degreeTerms% "00551 1;00557 -1;01516 -1;02900 -1;01767 -1;03316 -1;02877 -1;03577 -1;03297 -1;03676 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00557 P001.0478;01516 P002.0768;01767 P002.0909;02877 P002.0770;03297 P002.0771;02900 P002.0772;03316 P003.1007;03577 P002.0774;03676 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-533429) 33554432, degreeTerms% "00551 1;00552 -1;02236 -1;02900 -1;02853 -1;03316 -1;03209 -1;03577 -1;03555 -1;03676 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00552 P001.0478;02236 P002.0814;02853 P002.0778;02900 P002.0772;03316 P003.1007;03209 P002.0781;03555 P002.0813;03577 P002.0774;03676 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-784347) 67108864, degreeTerms% "00551 1;00567 -1;01474 -1;01767 -1;02853 -1;03316 -1;02812 -1;03297 -1;03555 -1;03676 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00567 P001.0478;01474 P002.0776;01767 P002.0909;02812 P002.0817;03297 P002.0771;02853 P002.0778;03316 P003.1007;03555 P002.0813;03676 P002.0775"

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

end EN.Certificate.ReplayDegreeRows.Rows05424
end

module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-388643) 67108864, degreeTerms% "05816 1;05817 -1;24540 -1;24624 -1;24981 -2;25052 -2;27371 -1;27393 -1;27683 -2;27724 -2;28024 -2;28072 -2;28839 -2;28917 -2;29567 -2;29658 -2;29857 -1;29903 -1;30143 -2;30234 -2;30265 -1;30301 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05817 P000.0049;24540 P001.0429;24624 P001.0383;24981 P001.0407;25052 P001.0384;24981 P001.0419;25052 P001.0385;27371 P001.0408;27393 P001.0386;27683 P001.0425;27724 P001.0387;28024 P001.0409;28072 P001.0388;28839 P001.0420;28917 P001.0389;29567 P001.0410;29658 P001.0390;27683 P001.0428;27724 P001.0432;28839 P001.0411;28917 P001.0392;28024 P001.0421;28072 P001.0433;29567 P001.0412;29658 P001.0394;29857 P001.0426;29903 P001.0395;30143 P001.0413;30234 P001.0396;30143 P001.0422;30234 P001.0397;30265 P001.0414;30301 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1131327) 67108864, degreeTerms% "00580 1;00583 -1;02045 -1;03108 -1;02797 -1;03529 -1;03026 -1;03607 -1;03342 -1;03706 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00583 P001.0478;02045 P002.0780;02797 P002.0817;03026 P002.0770;03342 P002.0771;03108 P002.0781;03529 P002.0813;03607 P002.0774;03706 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-471325) 33554432, degreeTerms% "00580 1;00581 -1;02256 -1;03108 -1;02936 -1;03529 -1;03062 -1;03607 -1;03468 -1;03706 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00581 P001.0478;02256 P002.0814;02936 P002.0820;03062 P002.0772;03468 P003.1007;03108 P002.0781;03529 P002.0813;03607 P002.0774;03706 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1745951) 67108864, degreeTerms% "00580 1;00599 -1;01528 -1;02797 -1;02936 -1;03529 -1;01780 -1;03342 -1;03468 -1;03706 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00599 P001.0478;01528 P002.0776;01780 P002.0909;02797 P002.0817;03342 P002.0771;02936 P002.0820;03468 P003.1007;03529 P002.0813;03706 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-882269) 33554432, degreeTerms% "00580 1;00589 -1;01665 -1;03026 -1;03062 -1;03607 -1;01780 -1;03342 -1;03468 -1;03706 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00589 P001.0478;01665 P002.0768;01780 P002.0909;03026 P002.0770;03342 P002.0771;03062 P002.0772;03468 P003.1007;03607 P002.0774;03706 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-302011) 33554432, degreeTerms% "02242 1;02244 -1;05827 -1;06771 -1;08807 -1;09301 -1;08891 -1;09349 -1;12104 -1;12225 -1;12752 -1;13008 -1;13602 -1;13805 -1;13620 -1;13823 -1;14040 -1;14316 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02244 P003.0966;05827 P003.1006;06771 P003.0971;08807 P003.0985;09301 P003.0972;08891 P003.0992;09349 P003.0973;12104 P003.0986;12225 P003.0974;12752 P003.1003;13008 P003.0979;13602 P003.0989;13805 P003.0980;13620 P003.1011;13823 P003.1009;14040 P003.0990;14316 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-418125) 67108864, degreeTerms% "02242 1;02256 -1;04633 -1;06771 -1;06616 -1;09301 -1;06651 -1;09349 -1;09077 -1;12225 -1;12436 -1;13008 -1;12711 -1;13805 -1;12736 -1;13823 -1;13444 -1;14316 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02256 P003.0966;04633 P003.0967;06616 P003.0968;06651 P003.0969;09077 P003.0970;06771 P003.0971;09301 P003.0972;09349 P003.0973;12225 P003.0974;12436 P003.0975;12711 P003.0976;12736 P003.1002;13444 P003.0978;13008 P003.0979;13805 P003.0980;13823 P003.1009;14316 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-657593) 33554432, degreeTerms% "02242 1;02251 -1;05307 -1;08807 -1;06616 -1;09301 -1;07530 -1;12104 -1;09077 -1;12225 -1;09947 -1;13602 -1;12711 -1;13805 -1;11048 -1;14040 -1;13444 -1;14316 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02251 P003.0966;05307 P003.0983;06616 P003.0968;07530 P003.0984;09077 P003.0970;08807 P003.0985;09301 P003.0972;12104 P003.0986;12225 P003.0974;09947 P003.0987;12711 P003.0976;11048 P003.0988;13444 P003.0978;13602 P003.0989;13805 P003.0980;14040 P003.0990;14316 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-218949) 8388608, degreeTerms% "02242 1;02247 -1;05405 -1;08891 -1;06651 -1;09349 -1;07530 -1;12104 -1;09077 -1;12225 -1;10010 -1;13620 -1;12736 -1;13823 -1;11048 -1;14040 -1;13444 -1;14316 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02247 P003.0966;05405 P003.0991;06651 P003.0969;07530 P003.0984;09077 P003.0970;08891 P003.0992;09349 P003.0973;12104 P003.0986;12225 P003.0974;10010 P003.0993;12736 P003.1002;11048 P003.0988;13444 P003.0978;13620 P003.1011;13823 P003.1009;14040 P003.0990;14316 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1185313) 33554432, degreeTerms% "02242 1;02243 -1;08645 -1;12752 -1;12436 -1;13008 -1;09947 -1;13602 -1;12711 -1;13805 -1;10010 -1;13620 -1;12736 -1;13823 -1;11048 -1;14040 -1;13444 -1;14316 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02243 P003.0966;08645 P003.0997;12436 P003.0975;09947 P003.0987;12711 P003.0976;10010 P003.0993;12736 P003.1002;11048 P003.0988;13444 P003.0978;12752 P003.1003;13008 P003.0979;13602 P003.0989;13805 P003.0980;13620 P003.1011;13823 P003.1009;14040 P003.0990;14316 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (661795) 67108864, degreeTerms% "02031 1;02045 -1;04562 -1;06660 -1;06406 -1;09181 -1;06462 -1;09221 -1;08910 -1;12139 -1;12374 -1;12878 -1;12647 -1;13664 -1;12673 -1;13725 -1;13417 -1;14243 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02045 P003.0966;04562 P003.0967;06406 P003.0968;06462 P003.0969;08910 P003.0970;06660 P003.0971;09181 P003.0972;09221 P003.0973;12139 P003.0974;12374 P003.0975;12647 P003.0976;12673 P003.0977;13417 P003.0978;12878 P003.0979;13664 P003.0980;13725 P003.0981;14243 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (219871) 33554432, degreeTerms% "02031 1;02033 -1;05826 -1;06660 -1;08660 -1;09181 -1;08716 -1;09221 -1;12021 -1;12139 -1;12750 -1;12878 -1;13461 -1;13664 -1;13522 -1;13725 -1;13967 -1;14243 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02033 P003.0966;05826 P003.0995;06660 P003.0971;08660 P003.0985;09181 P003.0972;08716 P003.0992;09221 P003.0973;12021 R003.1126;12139 P003.0974;12750 P003.0996;12878 P003.0979;13461 P003.0989;13664 P003.0980;13522 P003.0994;13725 P003.0981;13967 P003.0990;14243 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1195915) 67108864, degreeTerms% "02031 1;02040 -1;05216 -1;06406 -1;08660 -1;09181 -1;07498 -1;08910 -1;12021 -1;12139 -1;09856 -1;12647 -1;13461 -1;13664 -1;10996 -1;13417 -1;13967 -1;14243 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02040 P003.0966;05216 P003.0983;06406 P003.0968;07498 R003.1127;08910 P003.0970;08660 P003.0985;09181 P003.0972;12021 R003.1126;12139 P003.0974;09856 P003.0987;12647 P003.0976;10996 P003.0988;13417 P003.0978;13461 P003.0989;13664 P003.0980;13967 P003.0990;14243 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-204747) 67108864, degreeTerms% "02031 1;02036 -1;05370 -1;06462 -1;08716 -1;09221 -1;07498 -1;08910 -1;12021 -1;12139 -1;09982 -1;12673 -1;13522 -1;13725 -1;10996 -1;13417 -1;13967 -1;14243 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02036 P003.0966;05370 P003.0991;06462 P003.0969;07498 R003.1127;08910 P003.0970;08716 P003.0992;09221 P003.0973;12021 R003.1126;12139 P003.0974;09982 P003.0993;12673 P003.0977;10996 P003.0988;13417 P003.0978;13522 P003.0994;13725 P003.0981;13967 P003.0990;14243 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (5863) 67108864, degreeTerms% "02031 1;02032 -1;08618 -1;12374 -1;12750 -1;12878 -1;09856 -1;12647 -1;13461 -1;13664 -1;09982 -1;12673 -1;13522 -1;13725 -1;10996 -1;13417 -1;13967 -1;14243 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02032 P003.0966;08618 P003.0997;12374 P003.0975;09856 P003.0987;12647 P003.0976;09982 P003.0993;12673 P003.0977;10996 P003.0988;13417 P003.0978;12750 P003.0996;12878 P003.0979;13461 P003.0989;13664 P003.0980;13522 P003.0994;13725 P003.0981;13967 P003.0990;14243 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-453225) 33554432, degreeTerms% "05821 1;05827 -1;16466 -1;17236 -1;18512 -1;19335 -1;18521 -1;19342 -1;22578 -1;23169 -1;22326 -1;24333 -1;26161 -1;26850 -1;26180 -1;26860 -1;30332 -1;30785 -1;24286 -1;24353 -1;26752 -1;26884 -1;26758 -1;26890 -1;30765 -1;30820 -1;31331 -1;31365 -1;31445 -1;31500 -1;31452 -1;31507 -1;31574 -1;31616 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05827 R003.1128;16466 R003.1129;17236 R003.1130;18512 R003.1131;19335 R003.1132;18521 R003.1133;19342 R003.1134;22578 R003.1135;23169 R003.1136;22326 R003.1137;24333 R003.1138;26161 R003.1139;26850 R003.1140;26180 R003.1141;26860 R003.1142;30332 R003.1143;30785 R003.1144;24286 R003.1145;24353 R003.1146;26752 R003.1147;26884 R003.1148;26758 R003.1149;26890 R003.1150;30765 R003.1151;30820 R003.1152;31331 R003.1153;31365 R003.1154;31445 R003.1155;31500 R003.1156;31452 R003.1157;31507 R003.1158;31574 R003.1159;31616 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1250565) 67108864, degreeTerms% "05821 1;05826 -1;16478 -1;17236 -1;18542 -1;19335 -1;18547 -1;19342 -1;22599 -1;23169 -1;24268 -1;24333 -1;26718 -1;26850 -1;26728 -1;26860 -1;30748 -1;30785 -1;22353 -1;24353 -1;26195 -1;26884 -1;26206 -1;26890 -1;30359 -1;30820 -1;31342 -1;31365 -1;31463 -1;31500 -1;31467 -1;31507 -1;31585 -1;31616 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05826 R003.1128;16478 R003.1161;17236 R003.1130;18542 R003.1162;19335 R003.1132;18547 R003.1163;19342 R003.1134;22599 R003.1164;23169 R003.1136;24268 R003.1165;24333 R003.1138;26718 R003.1166;26850 R003.1140;26728 R003.1167;26860 R003.1142;30748 R003.1168;30785 R003.1144;22353 R003.1169;24353 R003.1146;26195 R003.1170;26884 R003.1148;26206 R003.1171;26890 R003.1150;30359 R003.1172;30820 R003.1152;31342 R003.1173;31365 R003.1154;31463 R003.1174;31500 R003.1156;31467 R003.1175;31507 R003.1158;31585 R003.1176;31616 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1555099) 33554432, degreeTerms% "05821 1;05825 -1;17942 -1;18512 -1;18542 -1;19335 -1;22483 -1;22578 -1;22599 -1;23169 -1;25982 -1;26161 -1;26718 -1;26850 -1;30302 -1;30332 -1;30748 -1;30785 -1;26006 -1;26752 -1;26195 -1;26884 -1;30313 -1;30765 -1;30359 -1;30820 -1;31391 -1;31445 -1;31463 -1;31500 -1;31530 -1;31574 -1;31585 -1;31616 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05825 R003.1128;17942 R003.1177;18512 R003.1131;18542 R003.1162;19335 R003.1132;22483 R003.1178;22578 R003.1135;22599 R003.1164;23169 R003.1136;25982 R003.1179;26161 R003.1139;26718 R003.1166;26850 R003.1140;30302 R003.1180;30332 R003.1143;30748 R003.1168;30785 R003.1144;26006 R003.1181;26752 R003.1147;26195 R003.1170;26884 R003.1148;30313 R003.1182;30765 R003.1151;30359 R003.1172;30820 R003.1152;31391 R003.1183;31445 R003.1155;31463 R003.1174;31500 R003.1156;31530 R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (246687) 67108864, degreeTerms% "05821 1;05824 -1;17957 -1;18521 -1;18547 -1;19342 -1;22483 -1;22578 -1;22599 -1;23169 -1;25991 -1;26180 -1;26728 -1;26860 -1;30302 -1;30332 -1;30748 -1;30785 -1;26024 -1;26758 -1;26206 -1;26890 -1;30313 -1;30765 -1;30359 -1;30820 -1;31398 -1;31452 -1;31467 -1;31507 -1;31530 -1;31574 -1;31585 -1;31616 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05824 R003.1128;17957 R003.1185;18521 R003.1133;18547 R003.1163;19342 R003.1134;22483 R003.1178;22578 R003.1135;22599 R003.1164;23169 R003.1136;25991 R003.1186;26180 R003.1141;26728 R003.1167;26860 R003.1142;30302 R003.1180;30332 R003.1143;30748 R003.1168;30785 R003.1144;26024 R003.1187;26758 R003.1149;26206 R003.1171;26890 R003.1150;30313 R003.1182;30765 R003.1151;30359 R003.1172;30820 R003.1152;31398 R003.1188;31452 R003.1157;31467 R003.1175;31507 R003.1158;31530 R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-555059) 33554432, degreeTerms% "05821 1;05823 -1;21903 -1;22326 -1;24268 -1;24333 -1;25982 -1;26161 -1;26718 -1;26850 -1;25991 -1;26180 -1;26728 -1;26860 -1;30302 -1;30332 -1;30748 -1;30785 -1;31299 -1;31331 -1;31342 -1;31365 -1;31391 -1;31445 -1;31463 -1;31500 -1;31398 -1;31452 -1;31467 -1;31507 -1;31530 -1;31574 -1;31585 -1;31616 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05823 R003.1128;21903 R003.1189;22326 R003.1137;24268 R003.1165;24333 R003.1138;25982 R003.1179;26161 R003.1139;26718 R003.1166;26850 R003.1140;25991 R003.1186;26180 R003.1141;26728 R003.1167;26860 R003.1142;30302 R003.1180;30332 R003.1143;30748 R003.1168;30785 R003.1144;31299 R003.1190;31331 R003.1153;31342 R003.1173;31365 R003.1154;31391 R003.1183;31445 R003.1155;31463 R003.1174;31500 R003.1156;31398 R003.1188;31452 R003.1157;31467 R003.1175;31507 R003.1158;31530 R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-111851) 8388608, degreeTerms% "05821 1;05822 -1;21923 -1;24286 -1;22353 -1;24353 -1;26006 -1;26752 -1;26195 -1;26884 -1;26024 -1;26758 -1;26206 -1;26890 -1;30313 -1;30765 -1;30359 -1;30820 -1;31299 -1;31331 -1;31342 -1;31365 -1;31391 -1;31445 -1;31463 -1;31500 -1;31398 -1;31452 -1;31467 -1;31507 -1;31530 -1;31574 -1;31585 -1;31616 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05822 R003.1128;21923 R003.1191;24286 R003.1145;22353 R003.1169;24353 R003.1146;26006 R003.1181;26752 R003.1147;26195 R003.1170;26884 R003.1148;26024 R003.1187;26758 R003.1149;26206 R003.1171;26890 R003.1150;30313 R003.1182;30765 R003.1151;30359 R003.1172;30820 R003.1152;31299 R003.1190;31331 R003.1153;31342 R003.1173;31365 R003.1154;31391 R003.1183;31445 R003.1155;31463 R003.1174;31500 R003.1156;31398 R003.1188;31452 R003.1157;31467 R003.1175;31507 R003.1158;31530 R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00639 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1401303) 33554432, degreeTerms% "00639 1;00642 -1;02062 -1;03124 -1;02873 -2;03574 -2;03400 -1;03734 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00642 P001.0478;02062 P002.0780;02873 P002.0817;02873 P002.0821;03400 P002.0771;03124 P002.0781;03574 P002.0813;03574 P002.0822;03734 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00639 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2171667) 67108864, degreeTerms% "00639 1;00640 -1;02273 -1;03124 -1;03012 -2;03574 -2;03484 -1;03734 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00640 P001.0478;02273 P002.0814;03012 P002.0820;03012 P002.0829;03484 P003.1007;03124 P002.0781;03574 P002.0813;03574 P002.0822;03734 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00639 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-800441) 33554432, degreeTerms% "00639 1;00648 -1;01586 -1;02873 -1;03012 -1;03574 -1;01812 -1;03400 -1;03484 -1;03734 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00648 P003.0998;01586 P002.0776;01812 P002.0909;02873 P002.0817;03400 P002.0771;03012 P002.0820;03484 P003.1007;03574 P002.0813;03734 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-800441) 33554432, degreeTerms% "00639 1;00648 -1;01586 -1;02873 -1;03012 -1;03574 -1;01812 -1;03400 -1;03484 -1;03734 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2230899) 67108864, degreeTerms% "02263 1;02265 -1;05833 -1;06777 -1;08828 -2;09315 -2;12117 -1;12231 -1;12758 -1;13014 -1;13614 -2;13817 -2;14047 -1;14323 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02265 P003.0966;05833 P003.1006;06777 P003.0971;08828 P003.0985;09315 P003.0972;08828 P003.0992;09315 P003.0973;12117 P003.0986;12231 P003.0974;12758 P003.1003;13014 P003.0979;13614 P003.0989;13817 P003.0980;13614 P003.0994;13817 P003.0981;14047 P003.0990;14323 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2613) 8388608, degreeTerms% "02263 1;02273 -1;04639 -1;06777 -1;06630 -2;09315 -2;09084 -1;12231 -1;12442 -1;13014 -1;12718 -2;13817 -2;13450 -1;14323 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02273 P003.0966;04639 P003.0967;06630 P003.0968;06630 P003.0969;09084 P003.0970;06777 P003.0971;09315 P003.0972;09315 P003.0973;12231 P003.0974;12442 P003.0975;12718 P003.0976;12718 P003.1002;13450 P003.0978;13014 P003.0979;13817 P003.0980;13817 P003.0981;14323 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-639097) 16777216, degreeTerms% "02263 1;02268 -1;05335 -1;08828 -1;06630 -1;09315 -1;07543 -1;12117 -1;09084 -1;12231 -1;09961 -1;13614 -1;12718 -1;13817 -1;11054 -1;14047 -1;13450 -1;14323 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02268 P003.1001;05335 P003.0983;06630 P003.0968;07543 P003.0984;09084 P003.0970;08828 P003.0985;09315 P003.0972;12117 P003.0986;12231 P003.0974;09961 P003.0987;12718 P003.0976;11054 P003.0988;13450 P003.0978;13614 P003.0989;13817 P003.0980;14047 P003.0990;14323 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-639097) 16777216, degreeTerms% "02263 1;02268 -1;05335 -1;08828 -1;06630 -1;09315 -1;07543 -1;12117 -1;09084 -1;12231 -1;09961 -1;13614 -1;12718 -1;13817 -1;11054 -1;14047 -1;13450 -1;14323 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7983301) 67108864, degreeTerms% "02263 1;02264 -1;08652 -1;12758 -1;12442 -1;13014 -1;09961 -2;13614 -2;12718 -2;13817 -2;11054 -1;14047 -1;13450 -1;14323 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02264 P003.0966;08652 P003.0997;12442 P003.0975;09961 P003.0987;12718 P003.0976;09961 P003.0993;12718 P003.1002;11054 P003.0988;13450 P003.0978;12758 P003.1003;13014 P003.0979;13614 P003.0989;13817 P003.0980;13614 P003.0994;13817 P003.0981;14047 P003.0990;14323 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (948549) 67108864, degreeTerms% "02052 1;02062 -1;04568 -1;06666 -1;06413 -2;09188 -2;08917 -1;12145 -1;12380 -1;12884 -1;12652 -2;13671 -2;13422 -1;14250 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02062 P003.0966;04568 P003.0967;06413 P003.0968;06413 P003.0969;08917 P003.0970;06666 P003.0971;09188 P003.0972;09188 P003.0973;12145 P003.0974;12380 P003.0975;12652 P003.0999;12652 P003.0977;13422 P003.1000;12884 P003.0979;13671 P003.0980;13671 P003.0981;14250 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1604513) 33554432, degreeTerms% "02052 1;02054 -1;05832 -1;06666 -1;08667 -2;09188 -2;12027 -1;12145 -1;12756 -1;12884 -1;13468 -2;13671 -2;13974 -1;14250 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02054 P003.0966;05832 P003.0995;06666 P003.0971;08667 P003.0985;09188 P003.0972;08667 P003.0992;09188 P003.0973;12027 R003.1126;12145 P003.0974;12756 P003.0996;12884 P003.0979;13468 P003.0989;13671 P003.0980;13468 P003.0994;13671 P003.0981;13974 P003.0990;14250 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (506707) 67108864, degreeTerms% "02052 1;02057 -1;05244 -1;06413 -1;08667 -1;09188 -1;07511 -1;08917 -1;12027 -1;12145 -1;09877 -1;12652 -1;13468 -1;13671 -1;11016 -1;13422 -1;13974 -1;14250 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02057 P003.1001;05244 P003.0983;06413 P003.0968;07511 R003.1127;08917 P003.0970;08667 P003.0985;09188 P003.0972;12027 R003.1126;12145 P003.0974;09877 P003.0987;12652 P003.0999;11016 P003.0988;13422 P003.1000;13468 P003.0989;13671 P003.0980;13974 P003.0990;14250 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (506707) 67108864, degreeTerms% "02052 1;02057 -1;05244 -1;06413 -1;08667 -1;09188 -1;07511 -1;08917 -1;12027 -1;12145 -1;09877 -1;12652 -1;13468 -1;13671 -1;11016 -1;13422 -1;13974 -1;14250 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-741543) 33554432, degreeTerms% "02052 1;02053 -1;08632 -1;12380 -1;12756 -1;12884 -1;09877 -2;12652 -2;13468 -2;13671 -2;11016 -1;13422 -1;13974 -1;14250 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02053 P003.0966;08632 P003.0997;12380 P003.0975;09877 P003.0987;12652 P003.0999;09877 P003.0993;12652 P003.0977;11016 P003.0988;13422 P003.1000;12756 P003.0996;12884 P003.0979;13468 P003.0989;13671 P003.0980;13468 P003.0994;13671 P003.0981;13974 P003.0990;14250 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1512417) 33554432, degreeTerms% "05828 1;05833 -1;16467 -1;17237 -1;18513 -2;19336 -2;22579 -1;23170 -1;22327 -1;24334 -1;26163 -2;26851 -2;30333 -1;30786 -1;24287 -1;24354 -1;26753 -2;26885 -2;30766 -1;30821 -1;31332 -1;31366 -1;31446 -2;31501 -2;31575 -1;31617 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05833 R003.1128;16467 R003.1129;17237 R003.1130;18513 R003.1131;19336 R003.1132;18513 R003.1133;19336 R003.1134;22579 R003.1135;23170 R003.1136;22327 R003.1137;24334 R003.1138;26163 R003.1139;26851 R003.1140;26163 R003.1141;26851 R003.1142;30333 R003.1143;30786 R003.1144;24287 R003.1145;24354 R003.1146;26753 R003.1147;26885 R003.1148;26753 R003.1149;26885 R003.1150;30766 R003.1151;30821 R003.1152;31332 R003.1153;31366 R003.1154;31446 R003.1155;31501 R003.1156;31446 R003.1157;31501 R003.1158;31575 R003.1159;31617 R003.1160"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1116281) 8388608, degreeTerms% "05828 1;05832 -1;16479 -1;17237 -1;18543 -2;19336 -2;22600 -1;23170 -1;24269 -1;24334 -1;26719 -2;26851 -2;30749 -1;30786 -1;22354 -1;24354 -1;26197 -2;26885 -2;30360 -1;30821 -1;31343 -1;31366 -1;31464 -2;31501 -2;31586 -1;31617 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05832 R003.1128;16479 R003.1161;17237 R003.1130;18543 R003.1162;19336 R003.1132;18543 R003.1163;19336 R003.1134;22600 R003.1164;23170 R003.1136;24269 R003.1165;24334 R003.1138;26719 R003.1166;26851 R003.1140;26719 R003.1167;26851 R003.1142;30749 R003.1168;30786 R003.1144;22354 R003.1169;24354 R003.1146;26197 R003.1170;26885 R003.1148;26197 R003.1171;26885 R003.1150;30360 R003.1172;30821 R003.1152;31343 R003.1173;31366 R003.1154;31464 R003.1174;31501 R003.1156;31464 R003.1175;31501 R003.1158;31586 R003.1176;31617 R003.1160"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (116981) 67108864, degreeTerms% "05828 1;05831 -1;17946 -1;18513 -1;18543 -1;19336 -1;22484 -1;22579 -1;22600 -1;23170 -1;25983 -1;26163 -1;26719 -1;26851 -1;30303 -1;30333 -1;30749 -1;30786 -1;26010 -1;26753 -1;26197 -1;26885 -1;30314 -1;30766 -1;30360 -1;30821 -1;31392 -1;31446 -1;31464 -1;31501 -1;31531 -1;31575 -1;31586 -1;31617 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05831 R003.1192;17946 R003.1177;18513 R003.1131;18543 R003.1162;19336 R003.1132;22484 R003.1178;22579 R003.1135;22600 R003.1164;23170 R003.1136;25983 R003.1179;26163 R003.1139;26719 R003.1166;26851 R003.1140;30303 R003.1180;30333 R003.1143;30749 R003.1168;30786 R003.1144;26010 R003.1181;26753 R003.1147;26197 R003.1170;26885 R003.1148;30314 R003.1182;30766 R003.1151;30360 R003.1172;30821 R003.1152;31392 R003.1183;31446 R003.1155;31464 R003.1174;31501 R003.1156;31531 R003.1184;31575 R003.1159;31586 R003.1176;31617 R003.1160"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (116981) 67108864, degreeTerms% "05828 1;05831 -1;17946 -1;18513 -1;18543 -1;19336 -1;22484 -1;22579 -1;22600 -1;23170 -1;25983 -1;26163 -1;26719 -1;26851 -1;30303 -1;30333 -1;30749 -1;30786 -1;26010 -1;26753 -1;26197 -1;26885 -1;30314 -1;30766 -1;30360 -1;30821 -1;31392 -1;31446 -1;31464 -1;31501 -1;31531 -1;31575 -1;31586 -1;31617 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1338661) 67108864, degreeTerms% "05828 1;05830 -1;21904 -1;22327 -1;24269 -1;24334 -1;25983 -2;26163 -2;26719 -2;26851 -2;30303 -1;30333 -1;30749 -1;30786 -1;31300 -1;31332 -1;31343 -1;31366 -1;31392 -2;31446 -2;31464 -2;31501 -2;31531 -1;31575 -1;31586 -1;31617 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05830 R003.1128;21904 R003.1189;22327 R003.1137;24269 R003.1165;24334 R003.1138;25983 R003.1179;26163 R003.1139;26719 R003.1166;26851 R003.1140;25983 R003.1186;26163 R003.1141;26719 R003.1167;26851 R003.1142;30303 R003.1180;30333 R003.1143;30749 R003.1168;30786 R003.1144;31300 R003.1190;31332 R003.1153;31343 R003.1173;31366 R003.1154;31392 R003.1183;31446 R003.1155;31464 R003.1174;31501 R003.1156;31392 R003.1188;31446 R003.1157;31464 R003.1175;31501 R003.1158;31531 R003.1184;31575 R003.1159;31586 R003.1176;31617 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (138765) 67108864, degreeTerms% "05828 1;05829 -1;21924 -1;24287 -1;22354 -1;24354 -1;26010 -2;26753 -2;26197 -2;26885 -2;30314 -1;30766 -1;30360 -1;30821 -1;31300 -1;31332 -1;31343 -1;31366 -1;31392 -2;31446 -2;31464 -2;31501 -2;31531 -1;31575 -1;31586 -1;31617 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05829 R003.1128;21924 R003.1191;24287 R003.1145;22354 R003.1169;24354 R003.1146;26010 R003.1181;26753 R003.1147;26197 R003.1170;26885 R003.1148;26010 R003.1187;26753 R003.1149;26197 R003.1171;26885 R003.1150;30314 R003.1182;30766 R003.1151;30360 R003.1172;30821 R003.1152;31300 R003.1190;31332 R003.1153;31343 R003.1173;31366 R003.1154;31392 R003.1183;31446 R003.1155;31464 R003.1174;31501 R003.1156;31392 R003.1188;31446 R003.1157;31464 R003.1175;31501 R003.1158;31531 R003.1184;31575 R003.1159;31586 R003.1176;31617 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-883207) 33554432, degreeTerms% "02068 1;02082 -1;04574 -1;06680 -1;06427 -1;09194 -1;06476 -1;09234 -1;08930 -1;12151 -1;12343 -1;12891 -1;12659 -1;13678 -1;12680 -1;13732 -1;13428 -1;14256 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02082 P003.0966;04574 P003.0967;06427 P003.0968;06476 P003.0969;08930 P003.0970;06680 P003.0971;09194 P003.0972;09234 P003.0973;12151 P003.0974;12343 P003.0975;12659 P003.0999;12680 P003.0977;13428 P003.1000;12891 P003.0979;13678 P003.0980;13732 P003.0981;14256 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1455779) 33554432, degreeTerms% "02068 1;02070 -1;05839 -1;06680 -1;08674 -1;09194 -1;08723 -1;09234 -1;12032 -1;12151 -1;12763 -1;12891 -1;13475 -1;13678 -1;13529 -1;13732 -1;13980 -1;14256 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02070 P003.0966;05839 P003.0995;06680 P003.0971;08674 P003.0985;09194 P003.0972;08723 P003.0992;09234 P003.0973;12032 R003.1126;12151 P003.0974;12763 P003.0996;12891 P003.0979;13475 P003.0989;13678 P003.0980;13529 P003.0994;13732 P003.0981;13980 P003.0990;14256 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2835505) 67108864, degreeTerms% "02068 1;02077 -1;05251 -1;06427 -1;08674 -1;09194 -1;07523 -1;08930 -1;12032 -1;12151 -1;09891 -1;12659 -1;13475 -1;13678 -1;11034 -1;13428 -1;13980 -1;14256 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02077 P003.0966;05251 P003.0983;06427 P003.0968;07523 R003.1127;08930 P003.0970;08674 P003.0985;09194 P003.0972;12032 R003.1126;12151 P003.0974;09891 P003.0987;12659 P003.0999;11034 P003.0988;13428 P003.1000;13475 P003.0989;13678 P003.0980;13980 P003.0990;14256 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-121927) 4194304, degreeTerms% "02068 1;02073 -1;05377 -1;06476 -1;08723 -1;09234 -1;07523 -1;08930 -1;12032 -1;12151 -1;09996 -1;12680 -1;13529 -1;13732 -1;11034 -1;13428 -1;13980 -1;14256 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02073 P003.0966;05377 P003.0991;06476 P003.0969;07523 R003.1127;08930 P003.0970;08723 P003.0992;09234 P003.0973;12032 R003.1126;12151 P003.0974;09996 P003.0993;12680 P003.0977;11034 P003.0988;13428 P003.1000;13529 P003.0994;13732 P003.0981;13980 P003.0990;14256 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1197251) 33554432, degreeTerms% "02068 1;02069 -1;08558 -1;12343 -1;12763 -1;12891 -1;09891 -1;12659 -1;13475 -1;13678 -1;09996 -1;12680 -1;13529 -1;13732 -1;11034 -1;13428 -1;13980 -1;14256 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02069 P003.0966;08558 P003.0997;12343 P003.0975;09891 P003.0987;12659 P003.0999;09996 P003.0993;12680 P003.0977;11034 P003.0988;13428 P003.1000;12763 P003.0996;12891 P003.0979;13475 P003.0989;13678 P003.0980;13529 P003.0994;13732 P003.0981;13980 P003.0990;14256 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2318609) 67108864, degreeTerms% "05834 1;05840 -1;16468 -1;17239 -1;18515 -1;19337 -1;18523 -1;19344 -1;22581 -1;23171 -1;22329 -1;24335 -1;26164 -1;26852 -1;26181 -1;26861 -1;30334 -1;30787 -1;24282 -1;24355 -1;26754 -1;26886 -1;26759 -1;26891 -1;30767 -1;30822 -1;31333 -1;31367 -1;31447 -1;31502 -1;31453 -1;31508 -1;31576 -1;31618 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05840 R003.1128;16468 R003.1129;17239 R003.1130;18515 R003.1131;19337 R003.1132;18523 R003.1133;19344 R003.1134;22581 R003.1135;23171 R003.1136;22329 R003.1137;24335 R003.1138;26164 R003.1139;26852 R003.1140;26181 R003.1141;26861 R003.1142;30334 R003.1143;30787 R003.1144;24282 R003.1145;24355 R003.1146;26754 R003.1147;26886 R003.1148;26759 R003.1149;26891 R003.1150;30767 R003.1151;30822 R003.1152;31333 R003.1153;31367 R003.1154;31447 R003.1155;31502 R003.1156;31453 R003.1157;31508 R003.1158;31576 R003.1159;31618 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-366219) 33554432, degreeTerms% "05834 1;05839 -1;16480 -1;17239 -1;18544 -1;19337 -1;18548 -1;19344 -1;22601 -1;23171 -1;24270 -1;24335 -1;26720 -1;26852 -1;26729 -1;26861 -1;30750 -1;30787 -1;22348 -1;24355 -1;26196 -1;26886 -1;26202 -1;26891 -1;30361 -1;30822 -1;31344 -1;31367 -1;31465 -1;31502 -1;31468 -1;31508 -1;31587 -1;31618 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05839 R003.1128;16480 R003.1161;17239 R003.1130;18544 R003.1162;19337 R003.1132;18548 R003.1163;19344 R003.1134;22601 R003.1164;23171 R003.1136;24270 R003.1165;24335 R003.1138;26720 R003.1166;26852 R003.1140;26729 R003.1167;26861 R003.1142;30750 R003.1168;30787 R003.1144;22348 R003.1169;24355 R003.1146;26196 R003.1170;26886 R003.1148;26202 R003.1171;26891 R003.1150;30361 R003.1172;30822 R003.1152;31344 R003.1173;31367 R003.1154;31465 R003.1174;31502 R003.1156;31468 R003.1175;31508 R003.1158;31587 R003.1176;31618 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-186317) 67108864, degreeTerms% "05834 1;05838 -1;17947 -1;18515 -1;18544 -1;19337 -1;22485 -1;22581 -1;22601 -1;23171 -1;25984 -1;26164 -1;26720 -1;26852 -1;30304 -1;30334 -1;30750 -1;30787 -1;26009 -1;26754 -1;26196 -1;26886 -1;30315 -1;30767 -1;30361 -1;30822 -1;31393 -1;31447 -1;31465 -1;31502 -1;31532 -1;31576 -1;31587 -1;31618 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05838 R003.1128;17947 R003.1177;18515 R003.1131;18544 R003.1162;19337 R003.1132;22485 R003.1178;22581 R003.1135;22601 R003.1164;23171 R003.1136;25984 R003.1179;26164 R003.1139;26720 R003.1166;26852 R003.1140;30304 R003.1180;30334 R003.1143;30750 R003.1168;30787 R003.1144;26009 R003.1181;26754 R003.1147;26196 R003.1170;26886 R003.1148;30315 R003.1182;30767 R003.1151;30361 R003.1172;30822 R003.1152;31393 R003.1183;31447 R003.1155;31465 R003.1174;31502 R003.1156;31532 R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2086217) 67108864, degreeTerms% "05834 1;05837 -1;17958 -1;18523 -1;18548 -1;19344 -1;22485 -1;22581 -1;22601 -1;23171 -1;25992 -1;26181 -1;26729 -1;26861 -1;30304 -1;30334 -1;30750 -1;30787 -1;26022 -1;26759 -1;26202 -1;26891 -1;30315 -1;30767 -1;30361 -1;30822 -1;31399 -1;31453 -1;31468 -1;31508 -1;31532 -1;31576 -1;31587 -1;31618 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05837 R003.1128;17958 R003.1185;18523 R003.1133;18548 R003.1163;19344 R003.1134;22485 R003.1178;22581 R003.1135;22601 R003.1164;23171 R003.1136;25992 R003.1186;26181 R003.1141;26729 R003.1167;26861 R003.1142;30304 R003.1180;30334 R003.1143;30750 R003.1168;30787 R003.1144;26022 R003.1187;26759 R003.1149;26202 R003.1171;26891 R003.1150;30315 R003.1182;30767 R003.1151;30361 R003.1172;30822 R003.1152;31399 R003.1188;31453 R003.1157;31468 R003.1175;31508 R003.1158;31532 R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-37501) 16777216, degreeTerms% "05834 1;05836 -1;21905 -1;22329 -1;24270 -1;24335 -1;25984 -1;26164 -1;26720 -1;26852 -1;25992 -1;26181 -1;26729 -1;26861 -1;30304 -1;30334 -1;30750 -1;30787 -1;31301 -1;31333 -1;31344 -1;31367 -1;31393 -1;31447 -1;31465 -1;31502 -1;31399 -1;31453 -1;31468 -1;31508 -1;31532 -1;31576 -1;31587 -1;31618 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05836 R003.1128;21905 R003.1189;22329 R003.1137;24270 R003.1165;24335 R003.1138;25984 R003.1179;26164 R003.1139;26720 R003.1166;26852 R003.1140;25992 R003.1186;26181 R003.1141;26729 R003.1167;26861 R003.1142;30304 R003.1180;30334 R003.1143;30750 R003.1168;30787 R003.1144;31301 R003.1190;31333 R003.1153;31344 R003.1173;31367 R003.1154;31393 R003.1183;31447 R003.1155;31465 R003.1174;31502 R003.1156;31399 R003.1188;31453 R003.1157;31468 R003.1175;31508 R003.1158;31532 R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-525197) 8388608, degreeTerms% "05834 1;05835 -1;21918 -1;24282 -1;22348 -1;24355 -1;26009 -1;26754 -1;26196 -1;26886 -1;26022 -1;26759 -1;26202 -1;26891 -1;30315 -1;30767 -1;30361 -1;30822 -1;31301 -1;31333 -1;31344 -1;31367 -1;31393 -1;31447 -1;31465 -1;31502 -1;31399 -1;31453 -1;31468 -1;31508 -1;31532 -1;31576 -1;31587 -1;31618 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05835 R003.1128;21918 R003.1191;24282 R003.1145;22348 R003.1169;24355 R003.1146;26009 R003.1181;26754 R003.1147;26196 R003.1170;26886 R003.1148;26022 R003.1187;26759 R003.1149;26202 R003.1171;26891 R003.1150;30315 R003.1182;30767 R003.1151;30361 R003.1172;30822 R003.1152;31301 R003.1190;31333 R003.1153;31344 R003.1173;31367 R003.1154;31393 R003.1183;31447 R003.1155;31465 R003.1174;31502 R003.1156;31399 R003.1188;31453 R003.1157;31468 R003.1175;31508 R003.1158;31532 R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00614 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-274115) 33554432, degreeTerms% "00614 1;00615 -1;02124 -1;03162 -1;02831 -1;03543 -1;03041 -1;03619 -1;03379 -1;03721 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00615 P001.0604;02124 P002.0780;02831 P002.0817;03041 P002.0770;03379 P002.0771;03162 P002.0781;03543 P002.0813;03619 P002.0774;03721 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-274115) 33554432, degreeTerms% "00614 1;00615 -1;02124 -1;03162 -1;02831 -1;03543 -1;03041 -1;03619 -1;03379 -1;03721 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00614 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-920633) 8388608, degreeTerms% "00614 1;00626 -1;01547 -1;02831 -2;03543 -1;01797 -1;03379 -2;03721 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00626 P001.0478;01547 P002.0776;01797 P002.0769;02831 P002.0817;03379 P002.0771;02831 P002.0820;03379 P002.0773;03543 P002.0813;03721 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00614 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2098097) 33554432, degreeTerms% "00614 1;00619 -1;01684 -1;03041 -2;03619 -1;01797 -1;03379 -2;03721 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00619 P001.0478;01684 P002.0768;01797 P002.0769;03041 P002.0770;03379 P002.0771;03041 P002.0772;03379 P002.0773;03619 P002.0774;03721 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-374721) 67108864, degreeTerms% "02110 1;02112 -1;05845 -1;06687 -1;08681 -1;09200 -1;08751 -1;09262 -1;12045 -1;12164 -1;12784 -1;12912 -1;13501 -1;13704 -1;13562 -1;13765 -1;13994 -1;14270 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02112 P003.0966;05845 P003.0995;06687 P003.0971;08681 P003.0985;09200 P003.0972;08751 P003.0992;09262 P003.0973;12045 P003.0986;12164 P003.0974;12784 P003.0996;12912 P003.0979;13501 P003.0989;13704 P003.0980;13562 P003.0994;13765 P003.0981;13994 P003.0990;14270 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1238069) 67108864, degreeTerms% "02110 1;02124 -1;04586 -1;06687 -1;06441 -1;09200 -1;06504 -1;09262 -1;08951 -1;12164 -1;12397 -1;12912 -1;12658 -1;13704 -1;12705 -1;13765 -1;13427 -1;14270 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02124 P003.0966;04586 P003.0967;06441 P003.0968;06504 P003.0969;08951 P003.0970;06687 P003.0971;09200 P003.0972;09262 P003.0973;12164 P003.0974;12397 P003.0975;12658 P003.0976;12705 P003.0977;13427 P003.0978;12912 P003.0979;13704 P003.0980;13765 P003.0981;14270 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1292563) 67108864, degreeTerms% "02110 1;02119 -1;05230 -1;08681 -1;06441 -1;09200 -1;07505 -1;12045 -1;08951 -1;12164 -1;09870 -1;13501 -1;12658 -1;13704 -1;11009 -1;13994 -1;13427 -1;14270 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02119 P003.0966;05230 P003.0983;06441 P003.0968;07505 P003.0984;08951 P003.0970;08681 P003.0985;09200 P003.0972;12045 P003.0986;12164 P003.0974;09870 P003.0987;12658 P003.0976;11009 P003.0988;13427 P003.0978;13501 P003.0989;13704 P003.0980;13994 P003.0990;14270 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-129187) 33554432, degreeTerms% "02110 1;02115 -1;05384 -1;08751 -1;06504 -1;09262 -1;07505 -1;12045 -1;08951 -1;12164 -1;09989 -1;13562 -1;12705 -1;13765 -1;11009 -1;13994 -1;13427 -1;14270 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02115 P003.0966;05384 P003.0991;06504 P003.0969;07505 P003.0984;08951 P003.0970;08751 P003.0992;09262 P003.0973;12045 P003.0986;12164 P003.0974;09989 P003.0993;12705 P003.0977;11009 P003.0988;13427 P003.0978;13562 P003.0994;13765 P003.0981;13994 P003.0990;14270 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-194791) 33554432, degreeTerms% "02110 1;02111 -1;08625 -1;12784 -1;12397 -1;12912 -1;09870 -1;13501 -1;12658 -1;13704 -1;09989 -1;13562 -1;12705 -1;13765 -1;11009 -1;13994 -1;13427 -1;14270 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02111 P003.0966;08625 P003.0997;12397 P003.0975;09870 P003.0987;12658 P003.0976;09989 P003.0993;12705 P003.0977;11009 P003.0988;13427 P003.0978;12784 P003.0996;12912 P003.0979;13501 P003.0989;13704 P003.0980;13562 P003.0994;13765 P003.0981;13994 P003.0990;14270 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-434193) 8388608, degreeTerms% "05841 1;05845 -1;16469 -1;17240 -1;18516 -1;19338 -1;18525 -1;19345 -1;22582 -1;23172 -1;22332 -1;24337 -2;26165 -1;26854 -2;26184 -1;26864 -2;30338 -1;30792 -2;24272 -1;26722 -1;26732 -1;30752 -1;31334 -1;31368 -1;31448 -1;31503 -1;31455 -1;31509 -1;31577 -1;31619 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05845 R003.1193;16469 R003.1129;17240 R003.1130;18516 R003.1131;19338 R003.1132;18525 R003.1133;19345 R003.1134;22582 R003.1135;23172 R003.1136;22332 R003.1137;24337 R003.1138;26165 R003.1139;26854 R003.1140;26184 R003.1141;26864 R003.1142;30338 R003.1143;30792 R003.1144;24272 R003.1145;24337 R003.1146;26722 R003.1147;26854 R003.1148;26732 R003.1149;26864 R003.1150;30752 R003.1151;30792 R003.1152;31334 R003.1153;31368 R003.1154;31448 R003.1155;31503 R003.1156;31455 R003.1157;31509 R003.1158;31577 R003.1159;31619 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-434193) 8388608, degreeTerms% "05841 1;05845 -1;16469 -1;17240 -1;18516 -1;19338 -1;18525 -1;19345 -1;22582 -1;23172 -1;24272 -1;24337 -2;26722 -1;26854 -2;26732 -1;26864 -2;30752 -1;30792 -2;22332 -1;26165 -1;26184 -1;30338 -1;31334 -1;31368 -1;31448 -1;31503 -1;31455 -1;31509 -1;31577 -1;31619 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05845 R003.1193;16469 R003.1129;17240 R003.1130;18516 R003.1131;19338 R003.1132;18525 R003.1133;19345 R003.1134;22582 R003.1135;23172 R003.1136;22332 R003.1137;24337 R003.1138;26165 R003.1139;26854 R003.1140;26184 R003.1141;26864 R003.1142;30338 R003.1143;30792 R003.1144;24272 R003.1145;24337 R003.1146;26722 R003.1147;26854 R003.1148;26732 R003.1149;26864 R003.1150;30752 R003.1151;30792 R003.1152;31334 R003.1153;31368 R003.1154;31448 R003.1155;31503 R003.1156;31455 R003.1157;31509 R003.1158;31577 R003.1159;31619 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2760845) 67108864, degreeTerms% "05841 1;05844 -1;17943 -1;18516 -2;19338 -1;22486 -1;22582 -2;23172 -1;25985 -2;26165 -2;26722 -2;26854 -2;30305 -2;30338 -2;30752 -2;30792 -2;31394 -1;31448 -2;31503 -1;31533 -1;31577 -2;31619 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05844 R003.1193;17943 R003.1177;18516 R003.1131;18516 R003.1162;19338 R003.1132;22486 R003.1178;22582 R003.1135;22582 R003.1164;23172 R003.1136;25985 R003.1179;26165 R003.1139;26722 R003.1166;26854 R003.1140;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;25985 R003.1181;26722 R003.1147;26165 R003.1170;26854 R003.1148;30305 R003.1182;30752 R003.1151;30338 R003.1172;30792 R003.1152;31394 R003.1183;31448 R003.1155;31448 R003.1174;31503 R003.1156;31533 R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06320
end

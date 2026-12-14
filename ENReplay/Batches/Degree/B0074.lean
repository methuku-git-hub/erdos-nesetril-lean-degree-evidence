module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.R000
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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P029

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-143789) 1048576, degreeTerms% "05008 1;05010 -1;16863 -1;18025 -1;17060 -1;18475 -1;21804 -1;21932 -2;22552 -1;24632 -1;25646 -1;24762 -1;25792 -1;26068 -2;26123 -2;26606 -2;26672 -2;19022 -1;22714 -1;19204 -1;22815 -1;27764 -1;27852 -1;27795 -1;27918 -1;27955 -1;28015 -2;28064 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05010 R002.0777;16863 R002.0810;17060 R002.0780;18025 R002.0811;18475 R002.0781;21804 R002.0812;21932 R002.0784;21932 R002.0813;22552 R002.0785;19022 R002.0814;19204 R002.0788;22714 R002.0815;22815 R002.0789;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;24632 R002.0818;24762 R002.0796;25646 R002.0819;25792 R002.0797;26068 R002.0820;26606 R002.0800;26123 R002.0821;26672 R002.0801;27764 R002.0822;27795 R002.0804;27852 R002.0823;27918 R002.0805;27955 R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5158577) 67108864, degreeTerms% "05008 1;05009 -1;18061 -1;18281 -1;22083 -1;22231 -1;19022 -1;19204 -1;22714 -1;22815 -1;24632 -1;25646 -1;24762 -1;25792 -1;26068 -1;26123 -1;26606 -1;26672 -1;27448 -1;27480 -2;27747 -1;27764 -2;27795 -2;27852 -2;27918 -2;27955 -1;28015 -2;28064 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05009 R002.0777;18061 R002.0826;18281 R002.0786;22083 R002.0827;22231 R002.0787;19022 R002.0814;19204 R002.0788;22714 R002.0815;22815 R002.0789;24632 R002.0828;25646 R002.0790;24762 R002.0829;25792 R002.0791;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;27448 R002.0830;27480 R002.0802;27480 R002.0831;27747 R002.0803;27764 R002.0822;27795 R002.0804;27852 R002.0823;27918 R002.0805;27764 R002.0832;27852 R002.0806;27795 R002.0833;27918 R002.0807;27955 R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5158577) 67108864, degreeTerms% "05008 1;05009 -1;18061 -1;22083 -1;18281 -1;22231 -1;24632 -1;24762 -1;25646 -1;25792 -1;19022 -1;22714 -1;19204 -1;22815 -1;26068 -1;26606 -1;26123 -1;26672 -1;27448 -1;27480 -2;27747 -1;27764 -2;27795 -2;27852 -2;27918 -2;27955 -1;28015 -2;28064 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05009 R002.0777;18061 R002.0826;18281 R002.0786;22083 R002.0827;22231 R002.0787;19022 R002.0814;19204 R002.0788;22714 R002.0815;22815 R002.0789;24632 R002.0828;25646 R002.0790;24762 R002.0829;25792 R002.0791;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;27448 R002.0830;27480 R002.0802;27480 R002.0831;27747 R002.0803;27764 R002.0822;27795 R002.0804;27852 R002.0823;27918 R002.0805;27764 R002.0832;27852 R002.0806;27795 R002.0833;27918 R002.0807;27955 R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1185859) 67108864, degreeTerms% "00482 1;00484 -1;01289 -1;02639 -1;01706 -1;03231 -1;02562 -1;03102 -1;03105 -1;03610 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00484 P002.0695;01289 P002.0696;02562 P002.0697;02639 P002.0698;03102 P002.0699;01706 P002.0767;03105 P002.0701;03231 P002.0766;03610 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-945041) 33554432, degreeTerms% "00482 1;00485 -1;01427 -1;02639 -1;02782 -1;03231 -1;01703 -1;03102 -1;03226 -1;03610 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00485 P002.0695;01427 P002.0710;01703 P002.0709;02639 P002.0698;03102 P002.0699;02782 P002.0742;03226 P002.0707;03231 P002.0766;03610 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-457027) 16777216, degreeTerms% "00482 1;00483 -1;01421 -1;01706 -1;02782 -1;03231 -1;02628 -1;03105 -1;03226 -1;03610 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00483 P002.0695;01421 P002.0704;02628 P002.0705;02782 P002.0742;03226 P002.0707;01706 P002.0767;03105 P002.0701;03231 P002.0766;03610 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4954785) 67108864, degreeTerms% "00482 1;00487 -1;01285 -1;02562 -1;01703 -1;03102 -1;02628 -1;03105 -1;03226 -1;03610 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00487 P002.0762;01285 P002.0708;01703 P002.0709;02562 P002.0697;03102 P002.0699;02628 P002.0705;03226 P002.0707;03105 P002.0701;03610 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1236275) 67108864, degreeTerms% "01415 1;01418 -1;05018 -1;05649 -1;07444 -1;08470 -1;06337 -1;06770 -1;09157 -1;09348 -1;09764 -1;10033 -1;10961 -1;11068 -1;10376 -1;10708 -1;11246 -1;11471 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01418 P002.0708;05018 P002.0751;05649 P002.0713;06337 P002.0728;06770 P002.0714;07444 P002.0736;08470 P002.0717;09157 P002.0730;09348 P002.0718;09764 P002.0737;10033 P002.0721;10376 P002.0732;10708 P002.0722;10961 P002.0738;11068 P002.0725;11246 P002.0734;11471 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1389563) 67108864, degreeTerms% "01415 1;01427 -1;04119 -1;05649 -1;05682 -1;08470 -1;04363 -1;06770 -1;06795 -1;09348 -1;07277 -1;10033 -1;10046 -1;11068 -1;07843 -1;10708 -1;10721 -1;11471 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01427 P002.0708;04119 P002.0711;04363 P002.0712;05649 P002.0713;06770 P002.0714;05682 P002.0715;06795 P002.0716;08470 P002.0717;09348 P002.0718;07277 P002.0719;07843 P002.0720;10033 P002.0721;10708 P002.0722;10046 P002.0723;10721 P002.0724;11068 P002.0725;11471 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1706367) 33554432, degreeTerms% "01415 1;01417 -1;05064 -1;07444 -1;05682 -1;08470 -1;06384 -1;09157 -1;06795 -1;09348 -1;09793 -1;10961 -1;10046 -1;11068 -1;10400 -1;11246 -1;10721 -1;11471 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01417 P002.0708;05064 P002.0739;05682 P002.0715;06384 P002.0729;06795 P002.0716;07444 P002.0736;08470 P002.0717;09157 P002.0730;09348 P002.0718;09793 P002.0750;10046 P002.0723;10400 P002.0748;10721 P002.0724;10961 P002.0738;11068 P002.0725;11246 P002.0734;11471 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2553981) 67108864, degreeTerms% "01415 1;01422 -1;04213 -1;06337 -1;04363 -1;06770 -1;06384 -1;09157 -1;06795 -1;09348 -1;07596 -1;10376 -1;07843 -1;10708 -1;10400 -1;11246 -1;10721 -1;11471 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01422 P002.0708;04213 P002.0760;04363 P002.0712;06337 P002.0728;06770 P002.0714;06384 P002.0729;06795 P002.0716;09157 P002.0730;09348 P002.0718;07596 P002.0764;07843 P002.0720;10376 P002.0732;10708 P002.0722;10400 P002.0748;10721 P002.0724;11246 P002.0734;11471 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-36025) 33554432, degreeTerms% "01415 1;01416 -1;07073 -1;09764 -1;07277 -1;10033 -1;09793 -1;10961 -1;10046 -1;11068 -1;07596 -1;10376 -1;07843 -1;10708 -1;10400 -1;11246 -1;10721 -1;11471 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01416 P002.0708;07073 P002.0741;07277 P002.0719;07596 P002.0764;07843 P002.0720;09764 P002.0737;10033 P002.0721;10376 P002.0732;10708 P002.0722;09793 P002.0750;10046 P002.0723;10400 P002.0748;10721 P002.0724;10961 P002.0738;11068 P002.0725;11246 P002.0734;11471 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2051497) 67108864, degreeTerms% "01275 1;01289 -1;04070 -1;05544 -1;04320 -1;06713 -1;05493 -1;08341 -1;06657 -1;09219 -1;07247 -1;09907 -1;07782 -1;10533 -1;09857 -1;10997 -1;10476 -1;11423 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01289 P002.0708;04070 P002.0711;04320 R002.0845;05493 P002.0713;06657 P002.0714;05544 P002.0715;06713 R002.0846;08341 P002.0717;09219 P002.0718;07247 P002.0719;07782 P002.0720;09857 P002.0721;10476 P002.0722;09907 P002.0723;10533 P002.0724;10997 P002.0725;11423 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-581873) 67108864, degreeTerms% "01275 1;01277 -1;05017 -1;05544 -1;06260 -1;06713 -1;07411 -1;08341 -1;09090 -1;09219 -1;09761 -1;09907 -1;10310 -1;10533 -1;10931 -1;10997 -1;11198 -1;11423 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01277 P002.0708;05017 P002.0739;05544 P002.0715;06260 P002.0729;06713 R002.0846;07411 P002.0736;08341 P002.0717;09090 P002.0730;09219 P002.0718;09761 P002.0740;09907 P002.0723;10310 P002.0733;10533 P002.0724;10931 P002.0747;10997 P002.0725;11198 P002.0734;11423 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-230997) 16777216, degreeTerms% "01275 1;01284 -1;04212 -1;04320 -1;06260 -1;06713 -1;06209 -1;06657 -1;09090 -1;09219 -1;07595 -1;07782 -1;10310 -1;10533 -1;10277 -1;10476 -1;11198 -1;11423 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01284 P002.0708;04212 P002.0727;04320 R002.0845;06209 P002.0728;06657 P002.0714;06260 P002.0729;06713 R002.0846;09090 P002.0730;09219 P002.0718;07595 P002.0731;07782 P002.0720;10277 P002.0732;10476 P002.0722;10310 P002.0733;10533 P002.0724;11198 P002.0734;11423 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (669213) 67108864, degreeTerms% "01275 1;01280 -1;04992 -1;05493 -1;07411 -1;08341 -1;06209 -1;06657 -1;09090 -1;09219 -1;09745 -1;09857 -1;10931 -1;10997 -1;10277 -1;10476 -1;11198 -1;11423 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01280 P002.0708;04992 P002.0735;05493 P002.0713;06209 P002.0728;06657 P002.0714;07411 P002.0736;08341 P002.0717;09090 P002.0730;09219 P002.0718;09745 P002.0749;09857 P002.0721;10277 P002.0732;10476 P002.0722;10931 P002.0747;10997 P002.0725;11198 P002.0734;11423 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-653341) 8388608, degreeTerms% "01275 1;01276 -1;07038 -1;07247 -1;09761 -1;09907 -1;07595 -1;07782 -1;10310 -1;10533 -1;09745 -1;09857 -1;10931 -1;10997 -1;10277 -1;10476 -1;11198 -1;11423 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01276 P002.0708;07038 P002.0741;07247 P002.0719;07595 P002.0731;07782 P002.0720;09745 P002.0749;09857 P002.0721;10277 P002.0732;10476 P002.0722;09761 P002.0740;09907 P002.0723;10310 P002.0733;10533 P002.0724;10931 P002.0747;10997 P002.0725;11198 P002.0734;11423 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-309109) 4194304, degreeTerms% "05012 1;05018 -1;16266 -1;16917 -1;17062 -1;18484 -1;18027 -1;18497 -1;21934 -1;22562 -1;18282 -1;22243 -1;19207 -1;22819 -1;25647 -1;25802 -1;26125 -1;26673 -1;22097 -1;22256 -1;24780 -1;25823 -1;22733 -1;22830 -1;26646 -1;26712 -1;27482 -1;27748 -1;27797 -1;27919 -1;27862 -1;27928 -1;28016 -1;28065 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05018 R002.0834;16266 R002.0778;16917 R002.0779;17062 R002.0780;18484 R002.0781;18027 R002.0782;18497 R002.0783;21934 R002.0784;22562 R002.0785;18282 R002.0835;22243 R002.0787;19207 R002.0788;22819 R002.0789;25647 R002.0790;25802 R002.0791;26125 R002.0792;26673 R002.0793;22097 R002.0794;22256 R002.0795;24780 R002.0796;25823 R002.0797;22733 R002.0798;22830 R002.0799;26646 R002.0800;26712 R002.0801;27482 R002.0802;27748 R002.0803;27797 R002.0804;27919 R002.0805;27862 R002.0806;27928 R002.0807;28016 R002.0808;28065 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4304557) 67108864, degreeTerms% "05012 1;05017 -1;16276 -1;16917 -1;18045 -1;18484 -1;17073 -1;18497 -1;21947 -1;22562 -1;22086 -1;22243 -1;22718 -1;22819 -1;24786 -1;25802 -1;26607 -1;26673 -1;18292 -1;22256 -1;25659 -1;25823 -1;19216 -1;22830 -1;26155 -1;26712 -1;27504 -1;27748 -1;27853 -1;27919 -1;27809 -1;27928 -1;28025 -1;28065 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05017 R002.0834;16276 R002.0836;16917 R002.0779;18045 R002.0811;18484 R002.0781;17073 R002.0837;18497 R002.0783;21947 R002.0813;22562 R002.0785;22086 R002.0827;22243 R002.0787;22718 R002.0815;22819 R002.0789;24786 R002.0829;25802 R002.0791;26607 R002.0817;26673 R002.0793;18292 R002.0838;22256 R002.0795;25659 R002.0839;25823 R002.0797;19216 R002.0840;22830 R002.0799;26155 R002.0821;26712 R002.0801;27504 R002.0831;27748 R002.0803;27853 R002.0823;27919 R002.0805;27809 R002.0833;27928 R002.0807;28025 R002.0825;28065 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-917585) 8388608, degreeTerms% "05012 1;05016 -1;16866 -1;17062 -1;18045 -1;18484 -1;21806 -1;21934 -1;21947 -1;22562 -1;19025 -1;19207 -1;22718 -1;22819 -1;26070 -1;26125 -1;26607 -1;26673 -1;24641 -1;24780 -1;25659 -1;25823 -1;26100 -1;26646 -1;26155 -1;26712 -1;27766 -1;27797 -1;27853 -1;27919 -1;27956 -1;28016 -1;28025 -1;28065 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05016 R002.0834;16866 R002.0810;17062 R002.0780;18045 R002.0811;18484 R002.0781;21806 R002.0812;21934 R002.0784;21947 R002.0813;22562 R002.0785;19025 R002.0814;19207 R002.0788;22718 R002.0815;22819 R002.0789;26070 R002.0816;26125 R002.0792;26607 R002.0817;26673 R002.0793;24641 R002.0818;24780 R002.0796;25659 R002.0839;25823 R002.0797;26100 R002.0820;26646 R002.0800;26155 R002.0821;26712 R002.0801;27766 R002.0822;27797 R002.0804;27853 R002.0823;27919 R002.0805;27956 R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-178649) 4194304, degreeTerms% "05012 1;05015 -1;16859 -1;18027 -1;17073 -1;18497 -1;21806 -1;21934 -1;21947 -1;22562 -1;24627 -1;25647 -1;24786 -1;25802 -1;26070 -1;26125 -1;26607 -1;26673 -1;19038 -1;22733 -1;19216 -1;22830 -1;26100 -1;26646 -1;26155 -1;26712 -1;27778 -1;27862 -1;27809 -1;27928 -1;27956 -1;28016 -1;28025 -1;28065 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05015 R002.0834;16859 R002.0847;18027 R002.0782;17073 R002.0837;18497 R002.0783;21806 R002.0812;21934 R002.0784;21947 R002.0813;22562 R002.0785;24627 R002.0848;25647 R002.0790;24786 R002.0829;25802 R002.0791;26070 R002.0816;26125 R002.0792;26607 R002.0817;26673 R002.0793;19038 R002.0842;22733 R002.0798;19216 R002.0840;22830 R002.0799;26100 R002.0820;26646 R002.0800;26155 R002.0821;26712 R002.0801;27778 R002.0832;27862 R002.0806;27809 R002.0833;27928 R002.0807;27956 R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1656749) 67108864, degreeTerms% "05012 1;05014 -1;18062 -1;18282 -1;22086 -1;22243 -1;19025 -1;19207 -1;22718 -1;22819 -1;24627 -1;25647 -1;24786 -1;25802 -1;26070 -1;26125 -1;26607 -1;26673 -1;27449 -1;27482 -1;27504 -1;27748 -1;27766 -1;27797 -1;27853 -1;27919 -1;27778 -1;27862 -1;27809 -1;27928 -1;27956 -1;28016 -1;28025 -1;28065 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05014 R002.0834;18062 R002.0826;18282 R002.0835;22086 R002.0827;22243 R002.0787;19025 R002.0814;19207 R002.0788;22718 R002.0815;22819 R002.0789;24627 R002.0848;25647 R002.0790;24786 R002.0829;25802 R002.0791;26070 R002.0816;26125 R002.0792;26607 R002.0817;26673 R002.0793;27449 R002.0830;27482 R002.0802;27504 R002.0831;27748 R002.0803;27766 R002.0822;27797 R002.0804;27853 R002.0823;27919 R002.0805;27778 R002.0832;27862 R002.0806;27809 R002.0833;27928 R002.0807;27956 R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (179255) 4194304, degreeTerms% "05012 1;05013 -1;18080 -1;22097 -1;18292 -1;22256 -1;24641 -1;24780 -1;25659 -1;25823 -1;19038 -1;22733 -1;19216 -1;22830 -1;26100 -1;26646 -1;26155 -1;26712 -1;27449 -1;27482 -1;27504 -1;27748 -1;27766 -1;27797 -1;27853 -1;27919 -1;27778 -1;27862 -1;27809 -1;27928 -1;27956 -1;28016 -1;28025 -1;28065 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05013 R002.0834;18080 R002.0843;22097 R002.0794;18292 R002.0838;22256 R002.0795;24641 R002.0818;24780 R002.0796;25659 R002.0839;25823 R002.0797;19038 R002.0842;22733 R002.0798;19216 R002.0840;22830 R002.0799;26100 R002.0820;26646 R002.0800;26155 R002.0821;26712 R002.0801;27449 R002.0830;27482 R002.0802;27504 R002.0831;27748 R002.0803;27766 R002.0822;27797 R002.0804;27853 R002.0823;27919 R002.0805;27778 R002.0832;27862 R002.0806;27809 R002.0833;27928 R002.0807;27956 R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (441555) 33554432, degreeTerms% "01312 1;01326 -1;04082 -1;05558 -1;04332 -1;06719 -1;05514 -1;08361 -1;06677 -1;09232 -1;07227 -1;09914 -1;07756 -1;10540 -1;09871 -1;11010 -1;10490 -1;11436 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01326 P002.0708;04082 P002.0711;04332 R002.0845;05514 P002.0713;06677 P002.0714;05558 P002.0715;06719 R002.0846;08361 P002.0717;09232 P002.0718;07227 P002.0719;07756 P002.0720;09871 P002.0721;10490 P002.0722;09914 P002.0723;10540 P002.0724;11010 P002.0725;11436 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1199749) 67108864, degreeTerms% "01312 1;01314 -1;05024 -1;05558 -1;06267 -1;06719 -1;07436 -1;08361 -1;09101 -1;09232 -1;09767 -1;09914 -1;10316 -1;10540 -1;10941 -1;11010 -1;11211 -1;11436 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01314 P002.0708;05024 P002.0739;05558 P002.0715;06267 P002.0729;06719 R002.0846;07436 P002.0736;08361 P002.0717;09101 P002.0730;09232 P002.0718;09767 P002.0750;09914 P002.0723;10316 P002.0748;10540 P002.0724;10941 P002.0747;11010 P002.0725;11211 P002.0734;11436 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (16229) 33554432, degreeTerms% "01312 1;01321 -1;04225 -1;04332 -1;06267 -1;06719 -1;06223 -1;06677 -1;09101 -1;09232 -1;07571 -1;07756 -1;10316 -1;10540 -1;10282 -1;10490 -1;11211 -1;11436 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01321 P002.0708;04225 P002.0727;04332 R002.0845;06223 P002.0728;06677 P002.0714;06267 P002.0729;06719 R002.0846;09101 P002.0730;09232 P002.0718;07571 P002.0731;07756 P002.0720;10282 P002.0732;10490 P002.0722;10316 P002.0748;10540 P002.0724;11211 P002.0734;11436 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3593045) 67108864, degreeTerms% "01312 1;01317 -1;05004 -1;05514 -1;07436 -1;08361 -1;06223 -1;06677 -1;09101 -1;09232 -1;09748 -1;09871 -1;10941 -1;11010 -1;10282 -1;10490 -1;11211 -1;11436 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01317 P002.0708;05004 P002.0735;05514 P002.0713;06223 P002.0728;06677 P002.0714;07436 P002.0736;08361 P002.0717;09101 P002.0730;09232 P002.0718;09748 P002.0749;09871 P002.0721;10282 P002.0732;10490 P002.0722;10941 P002.0747;11010 P002.0725;11211 P002.0734;11436 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-10657629) 67108864, degreeTerms% "01312 1;01313 -1;07018 -1;07227 -1;09767 -1;09914 -1;07571 -1;07756 -1;10316 -1;10540 -1;09748 -1;09871 -1;10941 -1;11010 -1;10282 -1;10490 -1;11211 -1;11436 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01313 P002.0708;07018 P002.0741;07227 P002.0719;07571 P002.0731;07756 P002.0720;09748 P002.0749;09871 P002.0721;10282 P002.0732;10490 P002.0722;09767 P002.0750;09914 P002.0723;10316 P002.0748;10540 P002.0724;10941 P002.0747;11010 P002.0725;11211 P002.0734;11436 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (52533) 8388608, degreeTerms% "05019 1;05025 -1;16267 -1;16919 -1;17064 -1;18485 -1;18029 -1;18499 -1;21936 -1;22563 -1;18284 -1;22244 -1;19208 -1;22820 -1;25649 -1;25803 -1;26126 -1;26674 -1;22099 -1;22259 -1;24774 -1;25824 -1;22737 -1;22834 -1;26647 -1;26713 -1;27483 -1;27749 -1;27798 -1;27920 -1;27863 -1;27929 -1;28017 -1;28066 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05025 R002.0834;16267 R002.0778;16919 R002.0779;17064 R002.0780;18485 R002.0781;18029 R002.0782;18499 R002.0783;21936 R002.0784;22563 R002.0785;18284 R002.0835;22244 R002.0787;19208 R002.0788;22820 R002.0789;25649 R002.0790;25803 R002.0791;26126 R002.0792;26674 R002.0793;22099 R002.0794;22259 R002.0795;24774 R002.0796;25824 R002.0797;22737 R002.0798;22834 R002.0799;26647 R002.0800;26713 R002.0801;27483 R002.0802;27749 R002.0803;27798 R002.0804;27920 R002.0805;27863 R002.0806;27929 R002.0807;28017 R002.0808;28066 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3870229) 67108864, degreeTerms% "05019 1;05024 -1;16277 -1;16919 -1;18046 -1;18485 -1;17075 -1;18499 -1;21948 -1;22563 -1;22087 -1;22244 -1;22719 -1;22820 -1;24789 -1;25803 -1;26608 -1;26674 -1;18294 -1;22259 -1;25660 -1;25824 -1;19219 -1;22834 -1;26157 -1;26713 -1;27506 -1;27749 -1;27854 -1;27920 -1;27810 -1;27929 -1;28026 -1;28066 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05024 R002.0834;16277 R002.0836;16919 R002.0779;18046 R002.0811;18485 R002.0781;17075 R002.0837;18499 R002.0783;21948 R002.0813;22563 R002.0785;22087 R002.0827;22244 R002.0787;22719 R002.0815;22820 R002.0789;24789 R002.0829;25803 R002.0791;26608 R002.0817;26674 R002.0793;18294 R002.0838;22259 R002.0795;25660 R002.0819;25824 R002.0797;19219 R002.0840;22834 R002.0799;26157 R002.0821;26713 R002.0801;27506 R002.0831;27749 R002.0803;27854 R002.0823;27920 R002.0805;27810 R002.0849;27929 R002.0807;28026 R002.0825;28066 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-11817939) 67108864, degreeTerms% "05019 1;05023 -1;16867 -1;17064 -1;18046 -1;18485 -1;21807 -1;21936 -1;21948 -1;22563 -1;19026 -1;19208 -1;22719 -1;22820 -1;26071 -1;26126 -1;26608 -1;26674 -1;24636 -1;24774 -1;25660 -1;25824 -1;26102 -1;26647 -1;26157 -1;26713 -1;27767 -1;27798 -1;27854 -1;27920 -1;27957 -1;28017 -1;28026 -1;28066 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05023 R002.0834;16867 R002.0810;17064 R002.0780;18046 R002.0811;18485 R002.0781;21807 R002.0812;21936 R002.0784;21948 R002.0813;22563 R002.0785;19026 R002.0814;19208 R002.0788;22719 R002.0815;22820 R002.0789;26071 R002.0816;26126 R002.0792;26608 R002.0817;26674 R002.0793;24636 R002.0818;24774 R002.0796;25660 R002.0819;25824 R002.0797;26102 R002.0820;26647 R002.0800;26157 R002.0821;26713 R002.0801;27767 R002.0822;27798 R002.0804;27854 R002.0823;27920 R002.0805;27957 R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-891927) 16777216, degreeTerms% "05019 1;05022 -1;16865 -1;18029 -1;17075 -1;18499 -1;21807 -1;21936 -1;21948 -1;22563 -1;24633 -1;25649 -1;24789 -1;25803 -1;26071 -1;26126 -1;26608 -1;26674 -1;19041 -1;22737 -1;19219 -1;22834 -1;26102 -1;26647 -1;26157 -1;26713 -1;27779 -1;27863 -1;27810 -1;27929 -1;27957 -1;28017 -1;28026 -1;28066 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05022 R002.0834;16865 R002.0847;18029 R002.0782;17075 R002.0837;18499 R002.0783;21807 R002.0812;21936 R002.0784;21948 R002.0813;22563 R002.0785;24633 R002.0848;25649 R002.0790;24789 R002.0829;25803 R002.0791;26071 R002.0816;26126 R002.0792;26608 R002.0817;26674 R002.0793;19041 R002.0842;22737 R002.0798;19219 R002.0840;22834 R002.0799;26102 R002.0820;26647 R002.0800;26157 R002.0821;26713 R002.0801;27779 R002.0850;27863 R002.0806;27810 R002.0849;27929 R002.0807;27957 R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1793983) 67108864, degreeTerms% "05019 1;05021 -1;18063 -1;18284 -1;22087 -1;22244 -1;19026 -1;19208 -1;22719 -1;22820 -1;24633 -1;25649 -1;24789 -1;25803 -1;26071 -1;26126 -1;26608 -1;26674 -1;27450 -1;27483 -1;27506 -1;27749 -1;27767 -1;27798 -1;27854 -1;27920 -1;27779 -1;27863 -1;27810 -1;27929 -1;27957 -1;28017 -1;28026 -1;28066 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05021 R002.0834;18063 R002.0826;18284 R002.0835;22087 R002.0827;22244 R002.0787;19026 R002.0814;19208 R002.0788;22719 R002.0815;22820 R002.0789;24633 R002.0848;25649 R002.0790;24789 R002.0829;25803 R002.0791;26071 R002.0816;26126 R002.0792;26608 R002.0817;26674 R002.0793;27450 R002.0830;27483 R002.0802;27506 R002.0831;27749 R002.0803;27767 R002.0822;27798 R002.0804;27854 R002.0823;27920 R002.0805;27779 R002.0850;27863 R002.0806;27810 R002.0849;27929 R002.0807;27957 R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (266385) 67108864, degreeTerms% "05019 1;05020 -1;18075 -1;22099 -1;18294 -1;22259 -1;24636 -1;24774 -1;25660 -1;25824 -1;19041 -1;22737 -1;19219 -1;22834 -1;26102 -1;26647 -1;26157 -1;26713 -1;27450 -1;27483 -1;27506 -1;27749 -1;27767 -1;27798 -1;27854 -1;27920 -1;27779 -1;27863 -1;27810 -1;27929 -1;27957 -1;28017 -1;28026 -1;28066 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05020 R002.0834;18075 R002.0843;22099 R002.0794;18294 R002.0838;22259 R002.0795;24636 R002.0818;24774 R002.0796;25660 R002.0819;25824 R002.0797;19041 R002.0842;22737 R002.0798;19219 R002.0840;22834 R002.0799;26102 R002.0820;26647 R002.0800;26157 R002.0821;26713 R002.0801;27450 R002.0830;27483 R002.0802;27506 R002.0831;27749 R002.0803;27767 R002.0822;27798 R002.0804;27854 R002.0823;27920 R002.0805;27779 R002.0850;27863 R002.0806;27810 R002.0849;27929 R002.0807;27957 R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2666491) 67108864, degreeTerms% "00521 1;00523 -1;01368 -1;02674 -1;01748 -1;03189 -2;02617 -1;03192 -1;03637 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00523 R000.0000;01368 P002.0756;01748 P002.0709;02674 P002.0755;03189 P002.0699;02617 P002.0742;03192 P002.0753;03189 P002.0754;03637 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2666491) 67108864, degreeTerms% "00521 1;00523 -1;01368 -1;02674 -1;02617 -1;03189 -2;01748 -1;03192 -1;03637 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00523 R000.0000;01368 P002.0756;01748 P002.0709;02674 P002.0755;03189 P002.0699;02617 P002.0742;03192 P002.0753;03189 P002.0754;03637 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-488143) 67108864, degreeTerms% "00521 1;00522 -1;01364 -1;01748 -1;02617 -1;03189 -1;02668 -1;03192 -2;03637 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00522 R000.0000;01364 P002.0708;01748 P002.0709;02617 P002.0697;03189 P002.0699;02668 P002.0705;03192 P002.0753;03192 P002.0701;03637 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-488143) 67108864, degreeTerms% "00521 1;00522 -1;01364 -1;02617 -1;01748 -1;03189 -1;02668 -1;03192 -2;03637 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00522 R000.0000;01364 P002.0708;01748 P002.0709;02617 P002.0697;03189 P002.0699;02668 P002.0705;03192 P002.0753;03192 P002.0701;03637 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-661897) 16777216, degreeTerms% "01354 1;01356 -1;05029 -1;05565 -1;07430 -1;08389 -1;06274 -1;06726 -1;09120 -1;09267 -1;09784 -1;09935 -1;10954 -1;11042 -1;10343 -1;10568 -1;11225 -1;11450 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01356 P002.0708;05029 P002.0739;05565 P002.0715;06274 P002.0729;06726 P002.0716;07430 P002.0736;08389 P002.0717;09120 P002.0730;09267 P002.0718;09784 P002.0740;09935 P002.0723;10343 P002.0733;10568 P002.0724;10954 P002.0738;11042 P002.0725;11225 P002.0734;11450 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1061219) 16777216, degreeTerms% "01354 1;01368 -1;04094 -1;05565 -1;05535 -1;08389 -1;04345 -1;06726 -1;06698 -1;09267 -1;07264 -1;09935 -1;09899 -1;11042 -1;07809 -1;10568 -1;10525 -1;11450 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01368 P002.0708;04094 P002.0711;04345 P002.0712;05535 P002.0713;06698 P002.0714;05565 P002.0715;06726 P002.0716;08389 P002.0717;09267 P002.0718;07264 P002.0719;07809 P002.0720;09899 P002.0721;10525 P002.0722;09935 P002.0723;10568 P002.0724;11042 P002.0725;11450 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2093769) 33554432, degreeTerms% "01354 1;01359 -1;05010 -1;07430 -1;05535 -1;08389 -1;06244 -1;09120 -1;06698 -1;09267 -1;09755 -1;10954 -1;09899 -1;11042 -1;10301 -1;11225 -1;10525 -1;11450 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01359 P002.0708;05010 P002.0735;05535 P002.0713;06244 P002.0728;06698 P002.0714;07430 P002.0736;08389 P002.0717;09120 P002.0730;09267 P002.0718;09755 P002.0749;09899 P002.0721;10301 P002.0732;10525 P002.0722;10954 P002.0738;11042 P002.0725;11225 P002.0734;11450 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-715285) 8388608, degreeTerms% "01354 1;01363 -1;04236 -1;06274 -1;04345 -1;06726 -1;06244 -1;09120 -1;06698 -1;09267 -1;07613 -1;10343 -1;07809 -1;10568 -1;10301 -1;11225 -1;10525 -1;11450 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01363 P002.0708;04236 P002.0727;04345 P002.0712;06244 P002.0728;06698 P002.0714;06274 P002.0729;06726 P002.0716;09120 P002.0730;09267 P002.0718;07613 P002.0731;07809 P002.0720;10301 P002.0732;10525 P002.0722;10343 P002.0733;10568 P002.0724;11225 P002.0734;11450 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4597743) 67108864, degreeTerms% "01354 1;01355 -1;07058 -1;09784 -1;07264 -1;09935 -1;09755 -1;10954 -1;09899 -1;11042 -1;07613 -1;10343 -1;07809 -1;10568 -1;10301 -1;11225 -1;10525 -1;11450 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01355 P002.0708;07058 P002.0741;07264 P002.0719;07613 P002.0731;07809 P002.0720;09755 P002.0749;09899 P002.0721;10301 P002.0732;10525 P002.0722;09784 P002.0740;09935 P002.0723;10343 P002.0733;10568 P002.0724;10954 P002.0738;11042 P002.0725;11225 P002.0734;11450 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-257461) 4194304, degreeTerms% "05026 1;05029 -1;16268 -1;16920 -1;17065 -1;18486 -2;18030 -1;21937 -1;22564 -1;18287 -1;22245 -2;19209 -1;22821 -2;25651 -1;25805 -2;26130 -1;26679 -2;22088 -1;24781 -1;22720 -1;26613 -1;27486 -1;27750 -1;27801 -1;27921 -2;27855 -1;28018 -1;28067 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05029 R002.0777;16268 R002.0778;16920 R002.0779;17065 R002.0780;18486 R002.0781;18030 R002.0782;18486 R002.0783;21937 R002.0784;22564 R002.0785;18287 R002.0835;22245 R002.0787;19209 R002.0788;22821 R002.0789;25651 R002.0790;25805 R002.0791;26130 R002.0792;26679 R002.0793;22088 R002.0794;22245 R002.0795;24781 R002.0796;25805 R002.0797;22720 R002.0798;22821 R002.0799;26613 R002.0800;26679 R002.0801;27486 R002.0802;27750 R002.0803;27801 R002.0804;27921 R002.0805;27855 R002.0806;27921 R002.0807;28018 R002.0808;28067 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-257461) 4194304, degreeTerms% "05026 1;05029 -1;16268 -1;16920 -1;18030 -1;18486 -2;17065 -1;21937 -1;22564 -1;22088 -1;22245 -2;22720 -1;22821 -2;24781 -1;25805 -2;26613 -1;26679 -2;18287 -1;25651 -1;19209 -1;26130 -1;27486 -1;27750 -1;27855 -1;27921 -2;27801 -1;28018 -1;28067 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05029 R002.0777;16268 R002.0778;16920 R002.0779;17065 R002.0780;18486 R002.0781;18030 R002.0782;18486 R002.0783;21937 R002.0784;22564 R002.0785;18287 R002.0835;22245 R002.0787;19209 R002.0788;22821 R002.0789;25651 R002.0790;25805 R002.0791;26130 R002.0792;26679 R002.0793;22088 R002.0794;22245 R002.0795;24781 R002.0796;25805 R002.0797;22720 R002.0798;22821 R002.0799;26613 R002.0800;26679 R002.0801;27486 R002.0802;27750 R002.0803;27801 R002.0804;27921 R002.0805;27855 R002.0806;27921 R002.0807;28018 R002.0808;28067 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1209921) 16777216, degreeTerms% "05026 1;05028 -1;16863 -1;17065 -1;18030 -1;18486 -1;21808 -1;21937 -2;22564 -1;19027 -1;19209 -1;22720 -1;22821 -1;26075 -2;26130 -2;26613 -2;26679 -2;24632 -1;24781 -1;25651 -1;25805 -1;27770 -1;27801 -1;27855 -1;27921 -1;27958 -1;28018 -2;28067 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05028 R002.0777;16863 R002.0851;17065 R002.0780;18030 R002.0811;18486 R002.0781;21808 R002.0812;21937 R002.0784;21937 R002.0813;22564 R002.0785;19027 R002.0814;19209 R002.0788;22720 R002.0815;22821 R002.0789;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;24632 R002.0852;24781 R002.0796;25651 R002.0819;25805 R002.0797;26075 R002.0820;26613 R002.0800;26130 R002.0821;26679 R002.0801;27770 R002.0822;27801 R002.0804;27855 R002.0823;27921 R002.0805;27958 R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1209921) 16777216, degreeTerms% "05026 1;05028 -1;16863 -1;18030 -1;17065 -1;18486 -1;21808 -1;21937 -2;22564 -1;24632 -1;25651 -1;24781 -1;25805 -1;26075 -2;26130 -2;26613 -2;26679 -2;19027 -1;22720 -1;19209 -1;22821 -1;27770 -1;27855 -1;27801 -1;27921 -1;27958 -1;28018 -2;28067 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05028 R002.0777;16863 R002.0851;17065 R002.0780;18030 R002.0811;18486 R002.0781;21808 R002.0812;21937 R002.0784;21937 R002.0813;22564 R002.0785;19027 R002.0814;19209 R002.0788;22720 R002.0815;22821 R002.0789;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;24632 R002.0852;24781 R002.0796;25651 R002.0819;25805 R002.0797;26075 R002.0820;26613 R002.0800;26130 R002.0821;26679 R002.0801;27770 R002.0822;27801 R002.0804;27855 R002.0823;27921 R002.0805;27958 R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1425341) 16777216, degreeTerms% "05026 1;05027 -1;18066 -1;18287 -1;22088 -1;22245 -1;19027 -1;19209 -1;22720 -1;22821 -1;24632 -1;25651 -1;24781 -1;25805 -1;26075 -1;26130 -1;26613 -1;26679 -1;27453 -1;27486 -2;27750 -1;27770 -2;27801 -2;27855 -2;27921 -2;27958 -1;28018 -2;28067 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05027 R002.0777;18066 R002.0826;18287 R002.0835;22088 R002.0827;22245 R002.0787;19027 R002.0814;19209 R002.0788;22720 R002.0815;22821 R002.0789;24632 R002.0848;25651 R002.0790;24781 R002.0829;25805 R002.0791;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;27453 R002.0830;27486 R002.0802;27486 R002.0831;27750 R002.0803;27770 R002.0822;27801 R002.0804;27855 R002.0823;27921 R002.0805;27770 R002.0832;27855 R002.0806;27801 R002.0833;27921 R002.0807;27958 R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1425341) 16777216, degreeTerms% "05026 1;05027 -1;18066 -1;22088 -1;18287 -1;22245 -1;24632 -1;24781 -1;25651 -1;25805 -1;19027 -1;22720 -1;19209 -1;22821 -1;26075 -1;26613 -1;26130 -1;26679 -1;27453 -1;27486 -2;27750 -1;27770 -2;27801 -2;27855 -2;27921 -2;27958 -1;28018 -2;28067 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05027 R002.0777;18066 R002.0826;18287 R002.0835;22088 R002.0827;22245 R002.0787;19027 R002.0814;19209 R002.0788;22720 R002.0815;22821 R002.0789;24632 R002.0848;25651 R002.0790;24781 R002.0829;25805 R002.0791;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;27453 R002.0830;27486 R002.0802;27486 R002.0831;27750 R002.0803;27770 R002.0822;27801 R002.0804;27855 R002.0823;27921 R002.0805;27770 R002.0832;27855 R002.0806;27801 R002.0833;27921 R002.0807;27958 R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3624627) 67108864, degreeTerms% "01394 1;01397 -1;05036 -1;05628 -1;07468 -1;08436 -1;06309 -1;06751 -1;09138 -1;09294 -1;09773 -1;09970 -1;10970 -1;11061 -1;10329 -1;10610 -1;11239 -1;11464 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01397 P002.0708;05036 P002.0751;05628 P002.0713;06309 P002.0728;06751 P002.0714;07468 P002.0736;08436 P002.0717;09138 P002.0730;09294 P002.0718;09773 P002.0749;09970 P002.0721;10329 P002.0732;10610 P002.0722;10970 P002.0747;11061 P002.0725;11239 P002.0734;11464 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-218591) 33554432, degreeTerms% "01394 1;01406 -1;04113 -1;05628 -1;05640 -1;08436 -1;04357 -1;06751 -1;06756 -1;09294 -1;07235 -1;09970 -1;09976 -1;11061 -1;07770 -1;10610 -1;10616 -1;11464 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01406 P002.0708;04113 P002.0711;04357 P002.0712;05628 P002.0713;06751 P002.0714;05640 P002.0715;06756 P002.0716;08436 P002.0717;09294 P002.0718;07235 P002.0719;07770 P002.0720;09970 P002.0721;10610 P002.0722;09976 P002.0723;10616 P002.0724;11061 P002.0725;11464 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6912497) 67108864, degreeTerms% "01394 1;01396 -1;05058 -1;07468 -1;05640 -1;08436 -1;06321 -1;09138 -1;06756 -1;09294 -1;09775 -1;10970 -1;09976 -1;11061 -1;10334 -1;11239 -1;10616 -1;11464 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01396 P002.0708;05058 P002.0739;05640 P002.0715;06321 P002.0729;06756 P002.0716;07468 P002.0736;08436 P002.0717;09138 P002.0730;09294 P002.0718;09775 P002.0750;09976 P002.0723;10334 P002.0748;10616 P002.0724;10970 P002.0747;11061 P002.0725;11239 P002.0734;11464 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1756787) 33554432, degreeTerms% "01394 1;01401 -1;04242 -1;06309 -1;04357 -1;06751 -1;06321 -1;09138 -1;06756 -1;09294 -1;07583 -1;10329 -1;07770 -1;10610 -1;10334 -1;11239 -1;10616 -1;11464 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01401 P002.0708;04242 P002.0760;04357 P002.0712;06309 P002.0728;06751 P002.0714;06321 P002.0729;06756 P002.0716;09138 P002.0730;09294 P002.0718;07583 P002.0731;07770 P002.0720;10329 P002.0732;10610 P002.0722;10334 P002.0748;10616 P002.0724;11239 P002.0734;11464 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (4363801) 67108864, degreeTerms% "01394 1;01395 -1;07026 -1;09773 -1;07235 -1;09970 -1;09775 -1;10970 -1;09976 -1;11061 -1;07583 -1;10329 -1;07770 -1;10610 -1;10334 -1;11239 -1;10616 -1;11464 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01395 P002.0708;07026 P002.0741;07235 P002.0719;07583 P002.0731;07770 P002.0720;09773 P002.0749;09970 P002.0721;10329 P002.0732;10610 P002.0722;09775 P002.0750;09976 P002.0723;10334 P002.0748;10616 P002.0724;10970 P002.0747;11061 P002.0725;11239 P002.0734;11464 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-230723) 33554432, degreeTerms% "05030 1;05036 -1;16269 -1;16922 -1;17068 -1;18488 -1;18031 -1;18492 -1;21938 -1;22565 -1;18285 -1;22248 -1;19211 -1;22824 -1;25650 -1;25806 -1;26132 -1;26680 -1;22093 -1;22251 -1;24784 -1;25812 -1;22727 -1;22826 -1;26621 -1;26687 -1;27488 -1;27751 -1;27803 -1;27922 -1;27859 -1;27925 -1;28019 -1;28068 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05036 R002.0834;16269 R002.0778;16922 R002.0779;17068 R002.0780;18488 R002.0781;18031 R002.0782;18492 R002.0783;21938 R002.0784;22565 R002.0785;18285 R002.0835;22248 R002.0787;19211 R002.0788;22824 R002.0789;25650 R002.0790;25806 R002.0791;26132 R002.0792;26680 R002.0793;22093 R002.0794;22251 R002.0795;24784 R002.0796;25812 R002.0797;22727 R002.0798;22826 R002.0799;26621 R002.0800;26687 R002.0801;27488 R002.0802;27751 R002.0803;27803 R002.0804;27922 R002.0805;27859 R002.0806;27925 R002.0807;28019 R002.0808;28068 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7922469) 67108864, degreeTerms% "05030 1;05035 -1;16273 -1;16922 -1;18041 -1;18488 -1;17070 -1;18492 -1;21943 -1;22565 -1;22090 -1;22248 -1;22724 -1;22824 -1;24775 -1;25806 -1;26614 -1;26680 -1;18290 -1;22251 -1;25656 -1;25812 -1;19213 -1;22826 -1;26137 -1;26687 -1;27492 -1;27751 -1;27856 -1;27922 -1;27806 -1;27925 -1;28022 -1;28068 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05035 R002.0834;16273 R002.0836;16922 R002.0779;18041 R002.0811;18488 R002.0781;17070 R002.0837;18492 R002.0783;21943 R002.0813;22565 R002.0785;22090 R002.0827;22248 R002.0787;22724 R002.0815;22824 R002.0789;24775 R002.0829;25806 R002.0791;26614 R002.0817;26680 R002.0793;18290 R002.0838;22251 R002.0795;25656 R002.0839;25812 R002.0797;19213 R002.0840;22826 R002.0799;26137 R002.0821;26687 R002.0801;27492 R002.0831;27751 R002.0803;27856 R002.0823;27922 R002.0805;27806 R002.0833;27925 R002.0807;28022 R002.0825;28068 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5957555) 67108864, degreeTerms% "05030 1;05034 -1;16870 -1;17068 -1;18041 -1;18488 -1;21809 -1;21938 -1;21943 -1;22565 -1;19030 -1;19211 -1;22724 -1;22824 -1;26077 -1;26132 -1;26614 -1;26680 -1;24643 -1;24784 -1;25656 -1;25812 -1;26082 -1;26621 -1;26137 -1;26687 -1;27772 -1;27803 -1;27856 -1;27922 -1;27959 -1;28019 -1;28022 -1;28068 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05034 R002.0834;16870 R002.0810;17068 R002.0780;18041 R002.0811;18488 R002.0781;21809 R002.0812;21938 R002.0784;21943 R002.0813;22565 R002.0785;19030 R002.0814;19211 R002.0788;22724 R002.0815;22824 R002.0789;26077 R002.0816;26132 R002.0792;26614 R002.0817;26680 R002.0793;24643 R002.0818;24784 R002.0796;25656 R002.0839;25812 R002.0797;26082 R002.0820;26621 R002.0800;26137 R002.0821;26687 R002.0801;27772 R002.0822;27803 R002.0804;27856 R002.0823;27922 R002.0805;27959 R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-301611) 2097152, degreeTerms% "05030 1;05033 -1;16864 -1;18031 -1;17070 -1;18492 -1;21809 -1;21938 -1;21943 -1;22565 -1;24631 -1;25650 -1;24775 -1;25806 -1;26077 -1;26132 -1;26614 -1;26680 -1;19033 -1;22727 -1;19213 -1;22826 -1;26082 -1;26621 -1;26137 -1;26687 -1;27775 -1;27859 -1;27806 -1;27925 -1;27959 -1;28019 -1;28022 -1;28068 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05033 R002.0834;16864 R002.0847;18031 R002.0782;17070 R002.0837;18492 R002.0783;21809 R002.0812;21938 R002.0784;21943 R002.0813;22565 R002.0785;24631 R002.0848;25650 R002.0790;24775 R002.0829;25806 R002.0791;26077 R002.0816;26132 R002.0792;26614 R002.0817;26680 R002.0793;19033 R002.0842;22727 R002.0798;19213 R002.0840;22826 R002.0799;26082 R002.0820;26621 R002.0800;26137 R002.0821;26687 R002.0801;27775 R002.0832;27859 R002.0806;27806 R002.0833;27925 R002.0807;27959 R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-492087) 67108864, degreeTerms% "05030 1;05032 -1;18064 -1;18285 -1;22090 -1;22248 -1;19030 -1;19211 -1;22724 -1;22824 -1;24631 -1;25650 -1;24775 -1;25806 -1;26077 -1;26132 -1;26614 -1;26680 -1;27455 -1;27488 -1;27492 -1;27751 -1;27772 -1;27803 -1;27856 -1;27922 -1;27775 -1;27859 -1;27806 -1;27925 -1;27959 -1;28019 -1;28022 -1;28068 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05032 R002.0834;18064 R002.0826;18285 R002.0835;22090 R002.0827;22248 R002.0787;19030 R002.0814;19211 R002.0788;22724 R002.0815;22824 R002.0789;24631 R002.0848;25650 R002.0790;24775 R002.0829;25806 R002.0791;26077 R002.0816;26132 R002.0792;26614 R002.0817;26680 R002.0793;27455 R002.0830;27488 R002.0802;27492 R002.0831;27751 R002.0803;27772 R002.0822;27803 R002.0804;27856 R002.0823;27922 R002.0805;27775 R002.0832;27859 R002.0806;27806 R002.0833;27925 R002.0807;27959 R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (61567) 67108864, degreeTerms% "05030 1;05031 -1;18071 -1;22093 -1;18290 -1;22251 -1;24643 -1;24784 -1;25656 -1;25812 -1;19033 -1;22727 -1;19213 -1;22826 -1;26082 -1;26621 -1;26137 -1;26687 -1;27455 -1;27488 -1;27492 -1;27751 -1;27772 -1;27803 -1;27856 -1;27922 -1;27775 -1;27859 -1;27806 -1;27925 -1;27959 -1;28019 -1;28022 -1;28068 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05031 R002.0834;18071 R002.0843;22093 R002.0794;18290 R002.0838;22251 R002.0795;24643 R002.0818;24784 R002.0796;25656 R002.0839;25812 R002.0797;19033 R002.0842;22727 R002.0798;19213 R002.0840;22826 R002.0799;26082 R002.0820;26621 R002.0800;26137 R002.0821;26687 R002.0801;27455 R002.0830;27488 R002.0802;27492 R002.0831;27751 R002.0803;27772 R002.0822;27803 R002.0804;27856 R002.0823;27922 R002.0805;27775 R002.0832;27859 R002.0806;27806 R002.0833;27925 R002.0807;27959 R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-458191) 67108864, degreeTerms% "00496 1;00497 -1;01347 -1;02715 -1;01734 -1;03243 -1;02578 -1;03139 -1;03158 -1;03621 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00497 P002.0695;01347 P002.0704;02578 P002.0705;02715 P002.0742;03139 P002.0707;01734 P002.0767;03158 P002.0701;03243 P002.0766;03621 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-585527) 16777216, degreeTerms% "00496 1;00500 -1;01443 -1;02715 -1;02709 -1;03243 -1;01719 -1;03139 -1;03137 -1;03621 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00500 P002.0695;01443 P002.0710;01719 P002.0709;02709 P002.0698;03137 P002.0699;02715 P002.0742;03139 P002.0707;03243 P002.0766;03621 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2212567) 67108864, degreeTerms% "00496 1;00498 -1;01342 -1;01734 -1;02709 -1;03243 -1;02573 -1;03158 -1;03137 -1;03621 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00498 P002.0695;01342 P002.0696;02573 P002.0697;02709 P002.0698;03137 P002.0699;01734 P002.0767;03158 P002.0701;03243 P002.0766;03621 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4853495) 67108864, degreeTerms% "00496 1;00507 -1;01302 -1;02578 -1;01719 -1;03139 -1;02573 -1;03158 -1;03137 -1;03621 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00507 P002.0695;01302 P002.0708;01719 P002.0709;02573 P002.0697;03137 P002.0699;02578 P002.0705;03139 P002.0707;03158 P002.0701;03621 P002.0703"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04784
end

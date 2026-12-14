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
public import ENReplay.Keys.P031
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00551 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2923403) 67108864, degreeTerms% "00551 1;00554 -1;02094 -1;02877 -1;03209 -1;03577 -1;02812 -1;03297 -1;03555 -1;03676 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00554 P001.0478;02094 P002.0780;02812 P002.0817;02877 P002.0770;03297 P002.0771;03209 P002.0781;03555 P002.0813;03577 P002.0774;03676 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (270535) 33554432, degreeTerms% "02224 1;02227 -1;05303 -1;06611 -1;07490 -1;09045 -1;08857 -1;09336 -1;12093 -1;12214 -1;09840 -1;12627 -1;10987 -1;13405 -1;13615 -1;13818 -1;14034 -1;14310 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02227 P003.0966;05303 P003.0991;06611 P003.0969;07490 P003.0984;09045 P003.0970;08857 P003.0992;09336 P003.0973;12093 P003.0986;12214 P003.0974;09840 P003.0993;12627 P003.1002;10987 P003.0988;13405 P003.0978;13615 P003.1011;13818 P003.1009;14034 P003.0990;14310 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-361603) 67108864, degreeTerms% "02224 1;02236 -1;04628 -1;06611 -1;06596 -1;09045 -1;06789 -1;09336 -1;09307 -1;12214 -1;12431 -1;12627 -1;12612 -1;13405 -1;13019 -1;13818 -1;13811 -1;14310 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02236 P003.0966;04628 P003.0967;06596 P003.0968;06611 P003.0969;09045 P003.0970;06789 P003.0971;09307 P003.0972;09336 P003.0973;12214 P003.0974;12431 P003.0975;12612 P003.0976;12627 P003.1002;13405 P003.0978;13019 P003.0979;13811 P003.0980;13818 P003.1009;14310 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1080469) 67108864, degreeTerms% "02224 1;02231 -1;05273 -1;07490 -1;06596 -1;09045 -1;08813 -1;12093 -1;09307 -1;12214 -1;09825 -1;10987 -1;12612 -1;13405 -1;13608 -1;14034 -1;13811 -1;14310 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02231 P003.0966;05273 P003.0983;06596 P003.0968;07490 P003.0984;09045 P003.0970;08813 P003.0985;09307 P003.0972;12093 P003.0986;12214 P003.0974;09825 P003.0987;12612 P003.0976;10987 P003.0988;13405 P003.0978;13608 P003.0989;13811 P003.0980;14034 P003.0990;14310 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3757645) 67108864, degreeTerms% "02224 1;02226 -1;05860 -1;08857 -1;06789 -1;09336 -1;08813 -1;12093 -1;09307 -1;12214 -1;12791 -1;13615 -1;13019 -1;13818 -1;13608 -1;14034 -1;13811 -1;14310 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02226 P003.0966;05860 P003.1006;06789 P003.0971;08813 P003.0985;09307 P003.0972;08857 P003.0992;09336 P003.0973;12093 P003.0986;12214 P003.0974;12791 P003.1003;13019 P003.0979;13608 P003.0989;13811 P003.0980;13615 P003.1011;13818 P003.1009;14034 P003.0990;14310 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02224 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1818149) 67108864, degreeTerms% "02224 1;02225 -1;08613 -1;09840 -1;12431 -1;12627 -1;09825 -1;10987 -1;12612 -1;13405 -1;12791 -1;13615 -1;13019 -1;13818 -1;13608 -1;14034 -1;13811 -1;14310 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02225 P003.0966;08613 P003.0997;12431 P003.0975;09825 P003.0987;12612 P003.0976;09840 P003.0993;12627 P003.1002;10987 P003.0988;13405 P003.0978;12791 P003.1003;13019 P003.0979;13608 P003.0989;13811 P003.0980;13615 P003.1011;13818 P003.1009;14034 P003.0990;14310 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1199601) 67108864, degreeTerms% "01502 1;01516 -1;04146 -1;05730 -1;04390 -1;06846 -1;05721 -1;08502 -1;06838 -1;09390 -1;07315 -1;10094 -1;07899 -1;10776 -1;10085 -1;11335 -1;10767 -1;11675 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01516 P002.0776;04146 P002.0782;04390 R003.1004;05721 P002.0784;06838 P002.0785;05730 P002.0786;06846 R003.1005;08502 P002.0788;09390 P002.0789;07315 P002.0790;07899 P002.0791;10085 P002.0792;10767 P002.0793;10094 P002.0794;10776 P002.0795;11335 P002.0796;11675 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-945599) 67108864, degreeTerms% "01502 1;01504 -1;05302 -1;05730 -1;06449 -1;06846 -1;08408 -1;08502 -1;09205 -1;09390 -1;09837 -1;10094 -1;10456 -1;10776 -1;11110 -1;11335 -1;11520 -1;11675 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01504 P002.0776;05302 P002.0816;05730 P002.0786;06449 P002.0800;06846 R003.1005;08408 P002.0808;08502 P002.0788;09205 P002.0801;09390 P002.0789;09837 P002.0812;10094 P002.0794;10456 P002.0804;10776 P002.0795;11110 P002.0810;11335 P002.0796;11520 P002.0805;11675 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-95293) 33554432, degreeTerms% "01502 1;01511 -1;04262 -1;04390 -1;06449 -1;06846 -1;06433 -1;06838 -1;09205 -1;09390 -1;07638 -1;07899 -1;10456 -1;10776 -1;10447 -1;10767 -1;11520 -1;11675 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01511 P002.0776;04262 P002.0818;04390 R003.1004;06433 P002.0799;06838 P002.0785;06449 P002.0800;06846 R003.1005;09205 P002.0801;09390 P002.0789;07638 P002.0819;07899 P002.0791;10447 P002.0803;10767 P002.0793;10456 P002.0804;10776 P002.0795;11520 P002.0805;11675 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-939197) 67108864, degreeTerms% "01502 1;01507 -1;05286 -1;05721 -1;08408 -1;08502 -1;06433 -1;06838 -1;09205 -1;09390 -1;09828 -1;10085 -1;11110 -1;11335 -1;10447 -1;10767 -1;11520 -1;11675 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01507 P002.0776;05286 P002.0807;05721 P002.0784;06433 P002.0799;06838 P002.0785;08408 P002.0808;08502 P002.0788;09205 P002.0801;09390 P002.0789;09828 P002.0809;10085 P002.0792;10447 P002.0803;10767 P002.0793;11110 P002.0810;11335 P002.0796;11520 P002.0805;11675 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01502 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (171471) 33554432, degreeTerms% "01502 1;01503 -1;07117 -1;07315 -1;09837 -1;10094 -1;07638 -1;07899 -1;10456 -1;10776 -1;09828 -1;10085 -1;11110 -1;11335 -1;10447 -1;10767 -1;11520 -1;11675 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01503 P002.0776;07117 P002.0811;07315 P002.0790;07638 P002.0819;07899 P002.0791;09828 P002.0809;10085 P002.0792;10447 P002.0803;10767 P002.0793;09837 P002.0812;10094 P002.0794;10456 P002.0804;10776 P002.0795;11110 P002.0810;11335 P002.0796;11520 P002.0805;11675 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-18227) 67108864, degreeTerms% "05297 1;05303 -1;16316 -1;16985 -1;17085 -1;18575 -1;18177 -1;18905 -1;22002 -1;22628 -1;18304 -1;22277 -1;19230 -1;22848 -1;25712 -1;25939 -1;26235 -1;26937 -1;24199 -1;24260 -1;24808 -1;26486 -1;26586 -1;26707 -1;28219 -1;28984 -1;27572 -1;28386 -1;27887 -1;29055 -1;29187 -1;29331 -1;29475 -1;29644 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05303 R002.0936;16316 R002.0937;16985 R002.0938;17085 R002.0939;18575 R002.0940;18177 R002.0941;18905 R002.0942;22002 R002.0943;22628 R002.0944;18304 R002.0945;22277 R002.0946;19230 R002.0947;22848 R002.0948;25712 R003.1006;25939 R003.1007;26235 R002.0951;26937 R002.0952;24199 R002.0953;24260 R002.0954;24808 R002.0955;26486 R002.0956;26586 R002.0957;26707 R002.0958;28219 R002.0959;28984 R003.0960;27572 R003.0961;28386 R003.0962;27887 R003.0963;29055 R003.0964;29187 R003.0965;29331 R003.0966;29475 R003.0967;29644 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-666453) 67108864, degreeTerms% "05297 1;05302 -1;16459 -1;16985 -1;18418 -1;18575 -1;18504 -1;18905 -1;22560 -1;22628 -1;22113 -1;22277 -1;22760 -1;22848 -1;25891 -1;25939 -1;26859 -1;26937 -1;22267 -1;24260 -1;25821 -1;26486 -1;26153 -1;26707 -1;28938 -1;28984 -1;28320 -1;28386 -1;29012 -1;29055 -1;29253 -1;29331 -1;29553 -1;29644 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05302 R002.0936;16459 R003.0969;16985 R002.0938;18418 R003.0970;18575 R002.0940;18504 R003.0971;18905 R002.0942;22560 R003.0972;22628 R002.0944;22113 R003.0973;22277 R002.0946;22760 R003.0974;22848 R002.0948;25891 R003.0975;25939 R003.1007;26859 R003.0976;26937 R002.0952;22267 R003.0977;24260 R002.0954;25821 R003.0978;26486 R002.0956;26153 R003.0979;26707 R002.0958;28938 R003.0980;28984 R003.0960;28320 R003.0981;28386 R003.0962;29012 R003.0982;29055 R003.0964;29253 R003.0983;29331 R003.0966;29553 R003.0984;29644 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-268289) 67108864, degreeTerms% "05297 1;05301 -1;16877 -1;17085 -1;18418 -1;18575 -1;21872 -1;22002 -1;22560 -1;22628 -1;19059 -1;19230 -1;22760 -1;22848 -1;26169 -1;26235 -1;26859 -1;26937 -1;24651 -1;24808 -1;25821 -1;26486 -1;28153 -1;28219 -1;28938 -1;28984 -1;27821 -1;27887 -1;29012 -1;29055 -1;29397 -1;29475 -1;29553 -1;29644 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05301 R002.0936;16877 R003.1010;17085 R002.0939;18418 R003.0970;18575 R002.0940;21872 R003.0986;22002 R002.0943;22560 R003.0972;22628 R002.0944;19059 R003.0987;19230 R002.0947;22760 R003.0974;22848 R002.0948;26169 R003.0988;26235 R002.0951;26859 R003.0976;26937 R002.0952;24651 R003.1011;24808 R002.0955;25821 R003.0978;26486 R002.0956;28153 R003.0990;28219 R002.0959;28938 R003.0980;28984 R003.0960;27821 R003.0991;27887 R003.0963;29012 R003.0982;29055 R003.0964;29397 R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (179539) 16777216, degreeTerms% "05297 1;05300 -1;17952 -1;18177 -1;18504 -1;18905 -1;21872 -1;22002 -1;22560 -1;22628 -1;25679 -1;25712 -1;25891 -1;25939 -1;26169 -1;26235 -1;26859 -1;26937 -1;26019 -1;26586 -1;26153 -1;26707 -1;28153 -1;28219 -1;28938 -1;28984 -1;29121 -1;29187 -1;29253 -1;29331 -1;29397 -1;29475 -1;29553 -1;29644 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05300 R002.0936;17952 R003.1008;18177 R002.0941;18504 R003.0971;18905 R002.0942;21872 R003.0986;22002 R002.0943;22560 R003.0972;22628 R002.0944;25679 R003.1009;25712 R003.1006;25891 R003.0975;25939 R003.1007;26169 R003.0988;26235 R002.0951;26859 R003.0976;26937 R002.0952;26019 R003.0995;26586 R002.0957;26153 R003.0979;26707 R002.0958;28153 R003.0990;28219 R002.0959;28938 R003.0980;28984 R003.0960;29121 R003.0996;29187 R003.0965;29253 R003.0983;29331 R003.0966;29397 R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1642457) 67108864, degreeTerms% "05297 1;05299 -1;18126 -1;18304 -1;22113 -1;22277 -1;19059 -1;19230 -1;22760 -1;22848 -1;25679 -1;25712 -1;25891 -1;25939 -1;26169 -1;26235 -1;26859 -1;26937 -1;27517 -1;27572 -1;28320 -1;28386 -1;27821 -1;27887 -1;29012 -1;29055 -1;29121 -1;29187 -1;29253 -1;29331 -1;29397 -1;29475 -1;29553 -1;29644 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05299 R002.0936;18126 R003.0997;18304 R002.0945;22113 R003.0973;22277 R002.0946;19059 R003.0987;19230 R002.0947;22760 R003.0974;22848 R002.0948;25679 R003.1009;25712 R003.1006;25891 R003.0975;25939 R003.1007;26169 R003.0988;26235 R002.0951;26859 R003.0976;26937 R002.0952;27517 R003.0998;27572 R003.0961;28320 R003.0981;28386 R003.0962;27821 R003.0991;27887 R003.0963;29012 R003.0982;29055 R003.0964;29121 R003.0996;29187 R003.0965;29253 R003.0983;29331 R003.0966;29397 R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05297 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-797781) 67108864, degreeTerms% "05297 1;05298 -1;21854 -1;24199 -1;22267 -1;24260 -1;24651 -1;24808 -1;25821 -1;26486 -1;26019 -1;26586 -1;26153 -1;26707 -1;28153 -1;28219 -1;28938 -1;28984 -1;27517 -1;27572 -1;28320 -1;28386 -1;27821 -1;27887 -1;29012 -1;29055 -1;29121 -1;29187 -1;29253 -1;29331 -1;29397 -1;29475 -1;29553 -1;29644 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05298 R002.0936;21854 R003.0999;24199 R002.0953;22267 R003.0977;24260 R002.0954;24651 R003.1011;24808 R002.0955;25821 R003.0978;26486 R002.0956;26019 R003.0995;26586 R002.0957;26153 R003.0979;26707 R002.0958;28153 R003.0990;28219 R002.0959;28938 R003.0980;28984 R003.0960;27517 R003.0998;27572 R003.0961;28320 R003.0981;28386 R003.0962;27821 R003.0991;27887 R003.0963;29012 R003.0982;29055 R003.0964;29121 R003.0996;29187 R003.0965;29253 R003.0983;29331 R003.0966;29397 R003.0992;29475 R003.0967;29553 R003.0984;29644 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-599273) 67108864, degreeTerms% "00596 1;00606 -1;01537 -1;02943 -1;01787 -1;03477 -1;02802 -1;03533 -1;03351 -1;03714 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00606 P001.0478;01537 P002.0776;01787 P002.0909;02802 P002.0817;03351 P002.0771;02943 P002.0820;03477 P003.1007;03533 P002.0813;03714 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-939765) 33554432, degreeTerms% "00596 1;00597 -1;02258 -1;02943 -1;03068 -1;03477 -1;03102 -1;03533 -1;03610 -1;03714 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00597 P001.0478;02258 P002.0814;02943 P002.0820;03068 P002.0772;03477 P003.1007;03102 P002.0781;03533 P002.0813;03610 P002.0822;03714 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1850549) 67108864, degreeTerms% "00596 1;00602 -1;01669 -1;01787 -1;03068 -1;03477 -1;03027 -1;03351 -1;03610 -1;03714 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00602 P001.0478;01669 P002.0768;01787 P002.0909;03027 P002.0821;03351 P002.0771;03068 P002.0772;03477 P003.1007;03610 P002.0822;03714 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00596 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1769421) 67108864, degreeTerms% "00596 1;00599 -1;02040 -1;02802 -1;03102 -1;03533 -1;03027 -1;03351 -1;03610 -1;03714 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00599 P001.0478;02040 P002.0780;02802 P002.0817;03027 P002.0821;03351 P002.0771;03102 P002.0781;03533 P002.0813;03610 P002.0822;03714 P002.0775"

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1602825) 67108864, degreeTerms% "02249 1;02253 -1;05310 -1;06618 -1;07534 -1;09080 -1;08808 -1;09302 -1;12106 -1;12227 -1;09952 -1;12716 -1;11052 -1;13448 -1;13603 -1;13806 -1;14042 -1;14318 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02253 P003.0966;05310 P003.0983;06618 P003.0968;07534 P003.0984;09080 P003.0970;08808 P003.0985;09302 P003.0972;12106 P003.0986;12227 P003.0974;09952 P003.0987;12716 P003.0976;11052 P003.0988;13448 P003.0978;13603 P003.0989;13806 P003.0980;14042 P003.0990;14318 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-118145) 67108864, degreeTerms% "02249 1;02258 -1;04635 -1;06618 -1;06652 -1;09080 -1;06770 -1;09302 -1;09348 -1;12227 -1;12438 -1;12716 -1;12740 -1;13448 -1;13007 -1;13806 -1;13823 -1;14318 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02258 P003.0966;04635 P003.0967;06618 P003.0968;06652 P003.0969;09080 P003.0970;06770 P003.0971;09302 P003.0972;09348 P003.0973;12227 P003.0974;12438 P003.0975;12716 P003.0976;12740 P003.1002;13448 P003.0978;13007 P003.0979;13806 P003.0980;13823 P003.0981;14318 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-258653) 33554432, degreeTerms% "02249 1;02252 -1;05406 -1;07534 -1;06652 -1;09080 -1;08890 -1;12106 -1;09348 -1;12227 -1;10014 -1;11052 -1;12740 -1;13448 -1;13620 -1;14042 -1;13823 -1;14318 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02252 P003.0966;05406 P003.0991;06652 P003.0969;07534 P003.0984;09080 P003.0970;08890 P003.0992;09348 P003.0973;12106 P003.0986;12227 P003.0974;10014 P003.0993;12740 P003.1002;11052 P003.0988;13448 P003.0978;13620 P003.0994;13823 P003.0981;14042 P003.0990;14318 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (371211) 67108864, degreeTerms% "02249 1;02251 -1;05825 -1;08808 -1;06770 -1;09302 -1;08890 -1;12106 -1;09348 -1;12227 -1;12749 -1;13603 -1;13007 -1;13806 -1;13620 -1;14042 -1;13823 -1;14318 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02251 P003.0966;05825 P003.1006;06770 P003.0971;08808 P003.0985;09302 P003.0972;08890 P003.0992;09348 P003.0973;12106 P003.0986;12227 P003.0974;12749 P003.1003;13007 P003.0979;13603 P003.0989;13806 P003.0980;13620 P003.0994;13823 P003.0981;14042 P003.0990;14318 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02249 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (511993) 67108864, degreeTerms% "02249 1;02250 -1;08648 -1;09952 -1;12438 -1;12716 -1;10014 -1;11052 -1;12740 -1;13448 -1;12749 -1;13603 -1;13007 -1;13806 -1;13620 -1;14042 -1;13823 -1;14318 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02250 P003.0966;08648 P003.0997;12438 P003.0975;09952 P003.0987;12716 P003.0976;10014 P003.0993;12740 P003.1002;11052 P003.0988;13448 P003.0978;12749 P003.1003;13007 P003.0979;13603 P003.0989;13806 P003.0980;13620 P003.0994;13823 P003.0981;14042 P003.0990;14318 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-204165) 67108864, degreeTerms% "01523 1;01537 -1;04152 -1;05745 -1;04396 -1;06913 -1;05689 -1;08481 -1;06857 -1;09404 -1;07357 -1;10141 -1;07982 -1;10828 -1;10113 -1;11342 -1;10795 -1;11682 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01537 P002.0776;04152 P002.0782;04396 R003.1004;05689 P002.0823;06857 P002.0785;05745 P002.0824;06913 R003.1005;08481 P002.0815;09404 P002.0789;07357 P002.0790;07982 P002.0791;10113 P002.0792;10795 P002.0793;10141 P002.0825;10828 P002.0826;11342 P002.0796;11682 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-133059) 33554432, degreeTerms% "01523 1;01525 -1;05309 -1;05745 -1;06512 -1;06913 -1;08341 -1;08481 -1;09219 -1;09404 -1;09949 -1;10141 -1;10582 -1;10828 -1;11117 -1;11342 -1;11527 -1;11682 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01525 P002.0776;05309 P002.0816;05745 P002.0824;06512 P002.0800;06913 R003.1005;08341 P002.0808;08481 P002.0815;09219 P002.0801;09404 P002.0789;09949 P002.0812;10141 P002.0825;10582 P002.0804;10828 P002.0826;11117 P002.0810;11342 P002.0796;11527 P002.0805;11682 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5627) 33554432, degreeTerms% "01523 1;01532 -1;04275 -1;04396 -1;06512 -1;06913 -1;06461 -1;06857 -1;09219 -1;09404 -1;07679 -1;07982 -1;10582 -1;10828 -1;10475 -1;10795 -1;11527 -1;11682 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01532 P002.0776;04275 P002.0798;04396 R003.1004;06461 P002.0799;06857 P002.0785;06512 P002.0800;06913 R003.1005;09219 P002.0801;09404 P002.0789;07679 P002.0802;07982 P002.0791;10475 P002.0803;10795 P002.0793;10582 P002.0804;10828 P002.0826;11527 P002.0805;11682 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-162757) 16777216, degreeTerms% "01523 1;01528 -1;05216 -1;05689 -1;08341 -1;08481 -1;06461 -1;06857 -1;09219 -1;09404 -1;09856 -1;10113 -1;11117 -1;11342 -1;10475 -1;10795 -1;11527 -1;11682 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01528 P002.0776;05216 P002.0807;05689 P002.0823;06461 P002.0799;06857 P002.0785;08341 P002.0808;08481 P002.0815;09219 P002.0801;09404 P002.0789;09856 P002.0809;10113 P002.0792;10475 P002.0803;10795 P002.0793;11117 P002.0810;11342 P002.0796;11527 P002.0805;11682 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01523 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-330877) 16777216, degreeTerms% "01523 1;01524 -1;07156 -1;07357 -1;09949 -1;10141 -1;07679 -1;07982 -1;10582 -1;10828 -1;09856 -1;10113 -1;11117 -1;11342 -1;10475 -1;10795 -1;11527 -1;11682 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01524 P002.0776;07156 P002.0811;07357 P002.0790;07679 P002.0802;07982 P002.0791;09856 P002.0809;10113 P002.0792;10475 P002.0803;10795 P002.0793;09949 P002.0812;10141 P002.0825;10582 P002.0804;10828 P002.0826;11117 P002.0810;11342 P002.0796;11527 P002.0805;11682 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1381193) 67108864, degreeTerms% "05304 1;05310 -1;16317 -1;16986 -1;17093 -1;18584 -1;18164 -1;18893 -1;22004 -1;22630 -1;18322 -1;22298 -1;19241 -1;22861 -1;25705 -1;25931 -1;26246 -1;26938 -1;24206 -1;24262 -1;24835 -1;26488 -1;26576 -1;26697 -1;28220 -1;28985 -1;27582 -1;28397 -1;27898 -1;29066 -1;29188 -1;29332 -1;29476 -1;29645 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05310 R002.0936;16317 R002.0937;16986 R002.0938;17093 R002.0939;18584 R002.0940;18164 R002.0941;18893 R002.0942;22004 R002.0943;22630 R002.0944;18322 R002.0945;22298 R002.0946;19241 R002.0947;22861 R002.0948;25705 R002.0949;25931 R002.0950;26246 R002.0951;26938 R002.0952;24206 R002.0953;24262 R003.1000;24835 R002.0955;26488 R003.1001;26576 R002.0957;26697 R002.0958;28220 R002.0959;28985 R003.0960;27582 R003.0961;28397 R003.0962;27898 R003.0963;29066 R003.0964;29188 R003.0965;29332 R003.0966;29476 R003.0967;29645 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-159063) 67108864, degreeTerms% "05304 1;05309 -1;16460 -1;16986 -1;18419 -1;18584 -1;18497 -1;18893 -1;22562 -1;22630 -1;22123 -1;22298 -1;22773 -1;22861 -1;25875 -1;25931 -1;26860 -1;26938 -1;22268 -1;24262 -1;25828 -1;26488 -1;26140 -1;26697 -1;28939 -1;28985 -1;28331 -1;28397 -1;29023 -1;29066 -1;29254 -1;29332 -1;29554 -1;29645 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05309 R002.0936;16460 R003.0969;16986 R002.0938;18419 R003.0970;18584 R002.0940;18497 R003.0971;18893 R002.0942;22562 R003.0972;22630 R002.0944;22123 R003.0973;22298 R002.0946;22773 R003.0974;22861 R002.0948;25875 R003.0975;25931 R002.0950;26860 R003.0976;26938 R002.0952;22268 R003.0977;24262 R003.1000;25828 R003.0978;26488 R003.1001;26140 R003.0979;26697 R002.0958;28939 R003.0980;28985 R003.0960;28331 R003.0981;28397 R003.0962;29023 R003.0982;29066 R003.0964;29254 R003.0983;29332 R003.0966;29554 R003.0984;29645 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-145535) 33554432, degreeTerms% "05304 1;05308 -1;16887 -1;17093 -1;18419 -1;18584 -1;21875 -1;22004 -1;22562 -1;22630 -1;19070 -1;19241 -1;22773 -1;22861 -1;26180 -1;26246 -1;26860 -1;26938 -1;24668 -1;24835 -1;25828 -1;26488 -1;28154 -1;28220 -1;28939 -1;28985 -1;27832 -1;27898 -1;29023 -1;29066 -1;29398 -1;29476 -1;29554 -1;29645 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05308 R002.0936;16887 R003.0985;17093 R002.0939;18419 R003.0970;18584 R002.0940;21875 R003.0986;22004 R002.0943;22562 R003.0972;22630 R002.0944;19070 R003.0987;19241 R002.0947;22773 R003.0974;22861 R002.0948;26180 R003.0988;26246 R002.0951;26860 R003.0976;26938 R002.0952;24668 R003.0989;24835 R002.0955;25828 R003.0978;26488 R003.1001;28154 R003.0990;28220 R002.0959;28939 R003.0980;28985 R003.0960;27832 R003.0991;27898 R003.0963;29023 R003.0982;29066 R003.0964;29398 R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-74009) 67108864, degreeTerms% "05304 1;05307 -1;17942 -1;18164 -1;18497 -1;18893 -1;21875 -1;22004 -1;22562 -1;22630 -1;25668 -1;25705 -1;25875 -1;25931 -1;26180 -1;26246 -1;26860 -1;26938 -1;26006 -1;26576 -1;26140 -1;26697 -1;28154 -1;28220 -1;28939 -1;28985 -1;29122 -1;29188 -1;29254 -1;29332 -1;29398 -1;29476 -1;29554 -1;29645 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05307 R002.0936;17942 R003.1008;18164 R002.0941;18497 R003.0971;18893 R002.0942;21875 R003.0986;22004 R002.0943;22562 R003.0972;22630 R002.0944;25668 R003.1009;25705 R002.0949;25875 R003.0975;25931 R002.0950;26180 R003.0988;26246 R002.0951;26860 R003.0976;26938 R002.0952;26006 R003.0995;26576 R002.0957;26140 R003.0979;26697 R002.0958;28154 R003.0990;28220 R002.0959;28939 R003.0980;28985 R003.0960;29122 R003.0996;29188 R003.0965;29254 R003.0983;29332 R003.0966;29398 R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (320335) 67108864, degreeTerms% "05304 1;05306 -1;18134 -1;18322 -1;22123 -1;22298 -1;19070 -1;19241 -1;22773 -1;22861 -1;25668 -1;25705 -1;25875 -1;25931 -1;26180 -1;26246 -1;26860 -1;26938 -1;27527 -1;27582 -1;28331 -1;28397 -1;27832 -1;27898 -1;29023 -1;29066 -1;29122 -1;29188 -1;29254 -1;29332 -1;29398 -1;29476 -1;29554 -1;29645 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05306 R002.0936;18134 R003.0997;18322 R002.0945;22123 R003.0973;22298 R002.0946;19070 R003.0987;19241 R002.0947;22773 R003.0974;22861 R002.0948;25668 R003.1009;25705 R002.0949;25875 R003.0975;25931 R002.0950;26180 R003.0988;26246 R002.0951;26860 R003.0976;26938 R002.0952;27527 R003.0998;27582 R003.0961;28331 R003.0981;28397 R003.0962;27832 R003.0991;27898 R003.0963;29023 R003.0982;29066 R003.0964;29122 R003.0996;29188 R003.0965;29254 R003.0983;29332 R003.0966;29398 R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05304 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-36205) 67108864, degreeTerms% "05304 1;05305 -1;21855 -1;24206 -1;22268 -1;24262 -1;24668 -1;24835 -1;25828 -1;26488 -1;26006 -1;26576 -1;26140 -1;26697 -1;28154 -1;28220 -1;28939 -1;28985 -1;27527 -1;27582 -1;28331 -1;28397 -1;27832 -1;27898 -1;29023 -1;29066 -1;29122 -1;29188 -1;29254 -1;29332 -1;29398 -1;29476 -1;29554 -1;29645 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05305 R002.0936;21855 R003.0999;24206 R002.0953;22268 R003.0977;24262 R003.1000;24668 R003.0989;24835 R002.0955;25828 R003.0978;26488 R003.1001;26006 R003.0995;26576 R002.0957;26140 R003.0979;26697 R002.0958;28154 R003.0990;28220 R002.0959;28939 R003.0980;28985 R003.0960;27527 R003.0998;27582 R003.0961;28331 R003.0981;28397 R003.0962;27832 R003.0991;27898 R003.0963;29023 R003.0982;29066 R003.0964;29122 R003.0996;29188 R003.0965;29254 R003.0983;29332 R003.0966;29398 R003.0992;29476 R003.0967;29554 R003.0984;29645 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1668977) 33554432, degreeTerms% "01560 1;01574 -1;04164 -1;05757 -1;04408 -1;06919 -1;05715 -1;08497 -1;06877 -1;09415 -1;07337 -1;10147 -1;07956 -1;10834 -1;10118 -1;11355 -1;10800 -1;11695 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01574 P002.0776;04164 P002.0782;04408 R003.1004;05715 P002.0823;06877 P002.0785;05757 P002.0824;06919 R003.1005;08497 P002.0815;09415 P002.0789;07337 P002.0790;07956 P002.0791;10118 P002.0792;10800 P002.0793;10147 P002.0794;10834 P002.0795;11355 P002.0796;11695 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1243859) 67108864, degreeTerms% "01560 1;01562 -1;05316 -1;05757 -1;06519 -1;06919 -1;08361 -1;08497 -1;09232 -1;09415 -1;09914 -1;10147 -1;10540 -1;10834 -1;11130 -1;11355 -1;11540 -1;11695 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01562 P002.0776;05316 P002.0816;05757 P002.0824;06519 P002.0800;06919 R003.1005;08361 P002.0808;08497 P002.0815;09232 P002.0801;09415 P002.0789;09914 P002.0812;10147 P002.0794;10540 P002.0804;10834 P002.0795;11130 P002.0810;11355 P002.0796;11540 P002.0805;11695 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1253235) 33554432, degreeTerms% "01560 1;01569 -1;04288 -1;04408 -1;06519 -1;06919 -1;06475 -1;06877 -1;09232 -1;09415 -1;07655 -1;07956 -1;10540 -1;10834 -1;10482 -1;10800 -1;11540 -1;11695 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01569 P002.0776;04288 P002.0798;04408 R003.1004;06475 P002.0799;06877 P002.0785;06519 P002.0800;06919 R003.1005;09232 P002.0801;09415 P002.0789;07655 P002.0802;07956 P002.0791;10482 P002.0803;10800 P002.0793;10540 P002.0804;10834 P002.0795;11540 P002.0805;11695 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-960213) 33554432, degreeTerms% "01560 1;01565 -1;05237 -1;05715 -1;08361 -1;08497 -1;06475 -1;06877 -1;09232 -1;09415 -1;09863 -1;10118 -1;11130 -1;11355 -1;10482 -1;10800 -1;11540 -1;11695 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01565 P002.0776;05237 P002.0807;05715 P002.0823;06475 P002.0799;06877 P002.0785;08361 P002.0808;08497 P002.0815;09232 P002.0801;09415 P002.0789;09863 P002.0809;10118 P002.0792;10482 P002.0803;10800 P002.0793;11130 P002.0810;11355 P002.0796;11540 P002.0805;11695 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01560 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-599441) 33554432, degreeTerms% "01560 1;01561 -1;07136 -1;07337 -1;09914 -1;10147 -1;07655 -1;07956 -1;10540 -1;10834 -1;09863 -1;10118 -1;11130 -1;11355 -1;10482 -1;10800 -1;11540 -1;11695 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01561 P002.0776;07136 P002.0811;07337 P002.0790;07655 P002.0802;07956 P002.0791;09863 P002.0809;10118 P002.0792;10482 P002.0803;10800 P002.0793;09914 P002.0812;10147 P002.0794;10540 P002.0804;10834 P002.0795;11130 P002.0810;11355 P002.0796;11540 P002.0805;11695 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1537) 4194304, degreeTerms% "05311 1;05317 -1;16318 -1;16988 -1;17095 -1;18585 -1;18167 -1;18895 -1;22006 -1;22631 -1;18323 -1;22299 -1;19242 -1;22862 -1;25707 -1;25933 -1;26247 -1;26939 -1;24203 -1;24263 -1;24829 -1;26489 -1;26578 -1;26699 -1;28221 -1;28986 -1;27583 -1;28398 -1;27899 -1;29067 -1;29189 -1;29333 -1;29477 -1;29646 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05317 R002.0936;16318 R002.0937;16988 R002.0938;17095 R002.0939;18585 R002.0940;18167 R002.0941;18895 R002.0942;22006 R002.0943;22631 R002.0944;18323 R002.0945;22299 R002.0946;19242 R002.0947;22862 R002.0948;25707 R002.0949;25933 R002.0950;26247 R002.0951;26939 R002.0952;24203 R002.0953;24263 R002.0954;24829 R002.0955;26489 R002.0956;26578 R002.0957;26699 R002.0958;28221 R002.0959;28986 R003.0960;27583 R003.0961;28398 R003.0962;27899 R003.0963;29067 R003.0964;29189 R003.0965;29333 R003.0966;29477 R003.0967;29646 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1625925) 67108864, degreeTerms% "05311 1;05316 -1;16461 -1;16988 -1;18420 -1;18585 -1;18499 -1;18895 -1;22563 -1;22631 -1;22124 -1;22299 -1;22774 -1;22862 -1;25877 -1;25933 -1;26861 -1;26939 -1;22259 -1;24263 -1;25824 -1;26489 -1;26141 -1;26699 -1;28940 -1;28986 -1;28332 -1;28398 -1;29024 -1;29067 -1;29255 -1;29333 -1;29555 -1;29646 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05316 R002.0936;16461 R003.0969;16988 R002.0938;18420 R003.0970;18585 R002.0940;18499 R003.0971;18895 R002.0942;22563 R003.0972;22631 R002.0944;22124 R003.0973;22299 R002.0946;22774 R003.0974;22862 R002.0948;25877 R003.0975;25933 R002.0950;26861 R003.0976;26939 R002.0952;22259 R003.0977;24263 R002.0954;25824 R003.0978;26489 R002.0956;26141 R003.0979;26699 R002.0958;28940 R003.0980;28986 R003.0960;28332 R003.0981;28398 R003.0962;29024 R003.0982;29067 R003.0964;29255 R003.0983;29333 R003.0966;29555 R003.0984;29646 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3564057) 67108864, degreeTerms% "05311 1;05315 -1;16888 -1;17095 -1;18420 -1;18585 -1;21876 -1;22006 -1;22563 -1;22631 -1;19071 -1;19242 -1;22774 -1;22862 -1;26181 -1;26247 -1;26861 -1;26939 -1;24663 -1;24829 -1;25824 -1;26489 -1;28155 -1;28221 -1;28940 -1;28986 -1;27833 -1;27899 -1;29024 -1;29067 -1;29399 -1;29477 -1;29555 -1;29646 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05315 R002.0936;16888 R003.0985;17095 R002.0939;18420 R003.0970;18585 R002.0940;21876 R003.0986;22006 R002.0943;22563 R003.0972;22631 R002.0944;19071 R003.0987;19242 R002.0947;22774 R003.0974;22862 R002.0948;26181 R003.0988;26247 R002.0951;26861 R003.0976;26939 R002.0952;24663 R003.0989;24829 R002.0955;25824 R003.0978;26489 R002.0956;28155 R003.0990;28221 R002.0959;28940 R003.0980;28986 R003.0960;27833 R003.0991;27899 R003.0963;29024 R003.0982;29067 R003.0964;29399 R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (125301) 67108864, degreeTerms% "05311 1;05314 -1;17945 -1;18167 -1;18499 -1;18895 -1;21876 -1;22006 -1;22563 -1;22631 -1;25671 -1;25707 -1;25877 -1;25933 -1;26181 -1;26247 -1;26861 -1;26939 -1;26007 -1;26578 -1;26141 -1;26699 -1;28155 -1;28221 -1;28940 -1;28986 -1;29123 -1;29189 -1;29255 -1;29333 -1;29399 -1;29477 -1;29555 -1;29646 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05314 R002.0936;17945 R003.1008;18167 R002.0941;18499 R003.0971;18895 R002.0942;21876 R003.0986;22006 R002.0943;22563 R003.0972;22631 R002.0944;25671 R003.1009;25707 R002.0949;25877 R003.0975;25933 R002.0950;26181 R003.0988;26247 R002.0951;26861 R003.0976;26939 R002.0952;26007 R003.0995;26578 R002.0957;26141 R003.0979;26699 R002.0958;28155 R003.0990;28221 R002.0959;28940 R003.0980;28986 R003.0960;29123 R003.0996;29189 R003.0965;29255 R003.0983;29333 R003.0966;29399 R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-196313) 33554432, degreeTerms% "05311 1;05313 -1;18135 -1;18323 -1;22124 -1;22299 -1;19071 -1;19242 -1;22774 -1;22862 -1;25671 -1;25707 -1;25877 -1;25933 -1;26181 -1;26247 -1;26861 -1;26939 -1;27528 -1;27583 -1;28332 -1;28398 -1;27833 -1;27899 -1;29024 -1;29067 -1;29123 -1;29189 -1;29255 -1;29333 -1;29399 -1;29477 -1;29555 -1;29646 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05313 R002.0936;18135 R003.0997;18323 R002.0945;22124 R003.0973;22299 R002.0946;19071 R003.0987;19242 R002.0947;22774 R003.0974;22862 R002.0948;25671 R003.1009;25707 R002.0949;25877 R003.0975;25933 R002.0950;26181 R003.0988;26247 R002.0951;26861 R003.0976;26939 R002.0952;27528 R003.0998;27583 R003.0961;28332 R003.0981;28398 R003.0962;27833 R003.0991;27899 R003.0963;29024 R003.0982;29067 R003.0964;29123 R003.0996;29189 R003.0965;29255 R003.0983;29333 R003.0966;29399 R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05311 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (766681) 67108864, degreeTerms% "05311 1;05312 -1;21846 -1;24203 -1;22259 -1;24263 -1;24663 -1;24829 -1;25824 -1;26489 -1;26007 -1;26578 -1;26141 -1;26699 -1;28155 -1;28221 -1;28940 -1;28986 -1;27528 -1;27583 -1;28332 -1;28398 -1;27833 -1;27899 -1;29024 -1;29067 -1;29123 -1;29189 -1;29255 -1;29333 -1;29399 -1;29477 -1;29555 -1;29646 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05312 R002.0936;21846 R003.0999;24203 R002.0953;22259 R003.0977;24263 R002.0954;24663 R003.0989;24829 R002.0955;25824 R003.0978;26489 R002.0956;26007 R003.0995;26578 R002.0957;26141 R003.0979;26699 R002.0958;28155 R003.0990;28221 R002.0959;28940 R003.0980;28986 R003.0960;27528 R003.0998;27583 R003.0961;28332 R003.0981;28398 R003.0962;27833 R003.0991;27899 R003.0963;29024 R003.0982;29067 R003.0964;29123 R003.0996;29189 R003.0965;29255 R003.0983;29333 R003.0966;29399 R003.0992;29477 R003.0967;29555 R003.0984;29646 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-932265) 67108864, degreeTerms% "00667 1;00672 -1;01616 -1;02977 -1;01829 -1;03435 -1;02920 -1;03600 -1;03438 -1;03755 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00672 P001.0478;01616 P002.0830;01829 P002.0769;02977 P002.0821;03435 P002.0771;02920 P002.0829;03438 P002.0831;03600 P002.0832;03755 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-126833) 33554432, degreeTerms% "00667 1;00669 -1;02146 -1;02977 -1;02916 -1;03435 -1;03173 -1;03600 -1;03594 -1;03755 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00669 P001.0478;02146 P002.0780;02916 P002.0817;02977 P002.0821;03435 P002.0771;03173 R003.1012;03594 P002.0813;03600 P002.0832;03755 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-129781) 16777216, degreeTerms% "00667 1;00675 -1;01612 -1;01829 -1;02916 -1;03435 -1;02966 -1;03438 -1;03594 -1;03755 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00675 P003.1004;01612 P002.0776;01829 P002.0769;02916 P002.0817;03435 P002.0771;02966 P002.0820;03438 P002.0831;03594 P002.0813;03755 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00667 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1095629) 33554432, degreeTerms% "00667 1;00668 -1;02140 -1;02920 -1;03173 -1;03600 -1;02966 -1;03438 -1;03594 -1;03755 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00668 P001.0478;02140 P002.0833;02966 P002.0820;02920 P002.0829;03438 P002.0831;03173 R003.1012;03594 P002.0813;03600 P002.0832;03755 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-264865) 8388608, degreeTerms% "02134 1;02137 -1;05324 -1;06492 -1;07520 -1;08967 -1;08731 -1;09242 -1;12053 -1;12178 -1;09959 -1;12700 -1;11031 -1;13441 -1;13549 -1;13752 -1;14002 -1;14278 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02137 P003.0966;05324 P003.0991;06492 P003.0969;07520 P003.0984;08967 P003.0970;08731 P003.0992;09242 P003.0973;12053 P003.0986;12178 P003.0974;09959 P003.0993;12700 P003.0977;11031 P003.0988;13441 P003.0978;13549 P003.0994;13752 P003.0981;14002 P003.0990;14278 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-84447) 4194304, degreeTerms% "02134 1;02146 -1;04593 -1;06492 -1;06456 -1;08967 -1;06692 -1;09242 -1;09213 -1;12178 -1;12404 -1;12700 -1;12669 -1;13441 -1;12917 -1;13752 -1;13717 -1;14278 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02146 P003.0966;04593 P003.0967;06456 P003.0968;06492 P003.0969;08967 P003.0970;06692 P003.0971;09213 P003.0972;09242 P003.0973;12178 P003.0974;12404 P003.0975;12669 P003.0976;12700 P003.0977;13441 P003.0978;12917 P003.0979;13717 P003.0980;13752 P003.0981;14278 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (24233) 33554432, degreeTerms% "02134 1;02141 -1;05259 -1;07520 -1;06456 -1;08967 -1;08701 -1;12053 -1;09213 -1;12178 -1;09888 -1;11031 -1;12669 -1;13441 -1;13514 -1;14002 -1;13717 -1;14278 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02141 P003.0966;05259 P003.0983;06456 P003.0968;07520 P003.0984;08967 P003.0970;08701 P003.0985;09213 P003.0972;12053 P003.0986;12178 P003.0974;09888 P003.0987;12669 P003.0976;11031 P003.0988;13441 P003.0978;13514 P003.0989;13717 P003.0980;14002 P003.0990;14278 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-18151) 33554432, degreeTerms% "02134 1;02136 -1;05848 -1;08731 -1;06692 -1;09242 -1;08701 -1;12053 -1;09213 -1;12178 -1;12787 -1;13549 -1;12917 -1;13752 -1;13514 -1;14002 -1;13717 -1;14278 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02136 P003.0966;05848 P003.0995;06692 P003.0971;08701 P003.0985;09213 P003.0972;08731 P003.0992;09242 P003.0973;12053 P003.0986;12178 P003.0974;12787 P003.0996;12917 P003.0979;13514 P003.0989;13717 P003.0980;13549 P003.0994;13752 P003.0981;14002 P003.0990;14278 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02134 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-190853) 16777216, degreeTerms% "02134 1;02135 -1;08640 -1;09959 -1;12404 -1;12700 -1;09888 -1;11031 -1;12669 -1;13441 -1;12787 -1;13549 -1;12917 -1;13752 -1;13514 -1;14002 -1;13717 -1;14278 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02135 P003.0966;08640 P003.0997;12404 P003.0975;09888 P003.0987;12669 P003.0976;09959 P003.0993;12700 P003.0977;11031 P003.0988;13441 P003.0978;12787 P003.0996;12917 P003.0979;13514 P003.0989;13717 P003.0980;13549 P003.0994;13752 P003.0981;14002 P003.0990;14278 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-187455) 8388608, degreeTerms% "01602 1;01616 -1;04176 -1;05764 -1;04421 -1;06926 -1;05736 -1;08511 -1;06898 -1;09434 -1;07374 -1;10167 -1;08009 -1;10861 -1;10132 -1;11390 -1;10819 -1;11727 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01616 P002.0776;04176 P002.0782;04421 P002.0783;05736 P002.0823;06898 P002.0785;05764 P002.0824;06926 P002.0787;08511 P002.0815;09434 P002.0789;07374 P002.0790;08009 P002.0791;10132 P002.0792;10819 P002.0793;10167 P002.0825;10861 P002.0826;11390 P002.0796;11727 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-999629) 67108864, degreeTerms% "01602 1;01604 -1;05323 -1;05764 -1;06526 -1;06926 -1;08382 -1;08511 -1;09253 -1;09434 -1;09956 -1;10167 -1;10596 -1;10861 -1;11165 -1;11390 -1;11572 -1;11727 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01604 P002.0776;05323 P002.0816;05764 P002.0824;06526 P002.0800;06926 P002.0787;08382 P002.0808;08511 P002.0815;09253 P002.0801;09434 P002.0789;09956 P002.0812;10167 P002.0825;10596 P002.0804;10861 P002.0826;11165 P002.0810;11390 P002.0796;11572 P002.0805;11727 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-543699) 67108864, degreeTerms% "01602 1;01611 -1;04299 -1;04421 -1;06526 -1;06926 -1;06496 -1;06898 -1;09253 -1;09434 -1;07697 -1;08009 -1;10596 -1;10861 -1;10510 -1;10819 -1;11572 -1;11727 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01611 P002.0776;04299 P002.0798;04421 P002.0783;06496 P002.0799;06898 P002.0785;06526 P002.0800;06926 P002.0787;09253 P002.0801;09434 P002.0789;07697 P002.0802;08009 P002.0791;10510 P002.0803;10819 P002.0793;10596 P002.0804;10861 P002.0826;11572 P002.0805;11727 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-875663) 33554432, degreeTerms% "01602 1;01607 -1;05258 -1;05736 -1;08382 -1;08511 -1;06496 -1;06898 -1;09253 -1;09434 -1;09884 -1;10132 -1;11165 -1;11390 -1;10510 -1;10819 -1;11572 -1;11727 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01607 P002.0776;05258 P002.0807;05736 P002.0823;06496 P002.0799;06898 P002.0785;08382 P002.0808;08511 P002.0815;09253 P002.0801;09434 P002.0789;09884 P002.0809;10132 P002.0792;10510 P002.0803;10819 P002.0793;11165 P002.0810;11390 P002.0796;11572 P002.0805;11727 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01602 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2081165) 67108864, degreeTerms% "01602 1;01603 -1;07176 -1;07374 -1;09956 -1;10167 -1;07697 -1;08009 -1;10596 -1;10861 -1;09884 -1;10132 -1;11165 -1;11390 -1;10510 -1;10819 -1;11572 -1;11727 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01603 P002.0776;07176 P002.0811;07374 P002.0790;07697 P002.0802;08009 P002.0791;09884 P002.0809;10132 P002.0792;10510 P002.0803;10819 P002.0793;09956 P002.0812;10167 P002.0825;10596 P002.0804;10861 P002.0826;11165 P002.0810;11390 P002.0796;11572 P002.0805;11727 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-715199) 67108864, degreeTerms% "05318 1;05324 -1;16319 -1;16989 -1;17096 -1;18586 -1;18168 -1;18896 -1;22007 -1;22632 -1;18324 -1;22300 -1;19243 -1;22863 -1;25708 -1;25935 -1;26251 -1;26944 -1;24187 -1;24249 -1;24836 -1;26472 -1;26555 -1;26676 -1;28225 -1;28989 -1;27586 -1;28402 -1;27903 -1;29070 -1;29190 -1;29334 -1;29478 -1;29647 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05324 R002.0936;16319 R002.0937;16989 R002.0938;17096 R002.0939;18586 R002.0940;18168 R002.0941;18896 R002.0942;22007 R002.0943;22632 R002.0944;18324 R002.0945;22300 R002.0946;19243 R002.0947;22863 R002.0948;25708 R002.0949;25935 R002.0950;26251 R002.0951;26944 R002.0952;24187 R002.0953;24249 R002.0954;24836 R002.0955;26472 R002.0956;26555 R002.0957;26676 R002.0958;28225 R002.0959;28989 R003.0960;27586 R003.0961;28402 R003.0962;27903 R003.0963;29070 R003.0964;29190 R003.0965;29334 R003.0966;29478 R003.0967;29647 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1064231) 67108864, degreeTerms% "05318 1;05323 -1;16447 -1;16989 -1;18415 -1;18586 -1;18479 -1;18896 -1;22557 -1;22632 -1;22125 -1;22300 -1;22775 -1;22863 -1;25879 -1;25935 -1;26866 -1;26944 -1;22241 -1;24249 -1;25798 -1;26472 -1;26127 -1;26676 -1;28943 -1;28989 -1;28336 -1;28402 -1;29027 -1;29070 -1;29256 -1;29334 -1;29556 -1;29647 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05323 R002.0936;16447 R003.0969;16989 R002.0938;18415 R003.1002;18586 R002.0940;18479 R003.0971;18896 R002.0942;22557 R003.1003;22632 R002.0944;22125 R003.0973;22300 R002.0946;22775 R003.0974;22863 R002.0948;25879 R003.0975;25935 R002.0950;26866 R003.0976;26944 R002.0952;22241 R003.0977;24249 R002.0954;25798 R003.0978;26472 R002.0956;26127 R003.0979;26676 R002.0958;28943 R003.0980;28989 R003.0960;28336 R003.0981;28402 R003.0962;29027 R003.0982;29070 R003.0964;29256 R003.0983;29334 R003.0966;29556 R003.0984;29647 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05488
end

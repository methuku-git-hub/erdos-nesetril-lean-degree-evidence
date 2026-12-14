module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-100003) 67108864, degreeTerms% "04492 1;04494 -1;16415 -1;16550 -1;17732 -1;17786 -1;17767 -1;17851 -1;21558 -1;21572 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -2;22924 -2;23241 -2;23289 -2;23648 -1;23671 -1;23712 -1;23760 -1;23791 -1;23825 -1;23859 -1;23901 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04494 R000.0214;16415 R000.0215;16550 R000.0168;17732 R000.0199;17786 R000.0169;17767 R000.0216;17851 R000.0172;21558 R000.0201;21572 R000.0173;22145 R000.0217;22190 R000.0176;22709 R000.0203;22764 R000.0177;22885 R000.0218;22924 R000.0180;23241 R000.0205;23289 R000.0181;22145 R000.0219;22190 R000.0184;22709 R000.0207;22764 R000.0185;22885 R000.0220;22924 R000.0188;23241 R000.0209;23289 R000.0189;23648 R000.0221;23671 R000.0192;23712 R000.0211;23760 R000.0193;23791 R000.0222;23825 R000.0196;23859 R000.0213;23901 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-100003) 67108864, degreeTerms% "04492 1;04494 -1;16415 -1;16550 -1;17732 -1;17786 -1;17767 -1;17851 -1;21558 -1;21572 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -2;22924 -2;23241 -2;23289 -2;23648 -1;23671 -1;23712 -1;23760 -1;23791 -1;23825 -1;23859 -1;23901 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-290631) 33554432, degreeTerms% "04492 1;04493 -1;21627 -1;21692 -1;22079 -1;22116 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -1;22924 -1;23241 -1;23289 -1;23482 -1;23507 -1;23611 -1;23632 -1;23648 -2;23671 -2;23712 -2;23760 -2;23791 -1;23825 -1;23859 -1;23901 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04493 R000.0223;21627 R000.0224;21692 R000.0174;22079 R000.0202;22116 R000.0175;22145 R000.0217;22190 R000.0176;22709 R000.0203;22764 R000.0177;22145 R000.0225;22190 R000.0178;22709 R000.0204;22764 R000.0179;22885 R000.0218;22924 R000.0180;23241 R000.0205;23289 R000.0181;23482 R000.0226;23507 R000.0190;23611 R000.0210;23632 R000.0191;23648 R000.0221;23671 R000.0192;23712 R000.0211;23760 R000.0193;23648 R000.0227;23671 R000.0194;23712 R000.0212;23760 R000.0195;23791 R000.0222;23825 R000.0196;23859 R000.0213;23901 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-290631) 33554432, degreeTerms% "04492 1;04493 -1;21627 -1;21692 -1;22079 -1;22116 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -1;22924 -1;23241 -1;23289 -1;23482 -1;23507 -1;23611 -1;23632 -1;23648 -2;23671 -2;23712 -2;23760 -2;23791 -1;23825 -1;23859 -1;23901 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2503729) 67108864, degreeTerms% "01859 1;01863 -1;04502 -1;06086 -1;06227 -2;08676 -2;09104 -1;12035 -1;12297 -1;12399 -1;12555 -2;12706 -2;12970 -1;13329 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01863 P002.0921;04502 P002.0922;06086 P002.0923;06227 P002.0924;08676 P002.0925;06227 P002.0926;08676 P002.0927;09104 P002.0928;12035 P002.0929;12297 P002.0930;12399 P002.0931;12555 P002.0953;12706 P002.0933;12555 P002.0954;12706 P002.0935;12970 P002.0936;13329 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1464291) 33554432, degreeTerms% "01859 1;01862 -1;04774 -1;06086 -1;07152 -2;08676 -2;11952 -1;12035 -1;07259 -1;12399 -1;09941 -2;12706 -2;13116 -1;13329 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01862 P002.0921;04774 P002.0938;06086 P002.0923;07152 P002.0939;08676 P002.0925;07152 P002.0940;08676 P002.0927;11952 P002.0941;12035 P002.0929;07259 P002.0942;12399 P002.0931;09941 P002.0943;12706 P002.0933;09941 P002.0944;12706 P002.0935;13116 P002.0945;13329 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-148057) 4194304, degreeTerms% "01859 1;01861 -1;05183 -1;06227 -1;07152 -1;08676 -1;08549 -1;09104 -1;11952 -1;12035 -1;09569 -1;12555 -1;09941 -1;12706 -1;12807 -1;12970 -1;13116 -1;13329 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01861 P002.0946;05183 P002.0947;06227 P002.0924;07152 P002.0939;08676 P002.0925;08549 P002.0948;09104 P002.0928;11952 P002.0941;12035 P002.0929;09569 P002.0949;12555 P002.0953;09941 P002.0943;12706 P002.0933;12807 P002.0950;12970 P002.0936;13116 P002.0945;13329 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-148057) 4194304, degreeTerms% "01859 1;01861 -1;05183 -1;06227 -1;07152 -1;08676 -1;08549 -1;09104 -1;11952 -1;12035 -1;09569 -1;12555 -1;09941 -1;12706 -1;12807 -1;12970 -1;13116 -1;13329 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5635649) 67108864, degreeTerms% "01859 1;01860 -1;05989 -1;12297 -1;07259 -1;12399 -1;09569 -2;12555 -2;09941 -2;12706 -2;12807 -1;12970 -1;13116 -1;13329 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01860 P002.0921;05989 P002.0951;12297 P002.0930;07259 P002.0942;12399 P002.0931;09569 P002.0949;12555 P002.0953;09941 P002.0943;12706 P002.0933;09569 P002.0952;12555 P002.0954;09941 P002.0944;12706 P002.0935;12807 P002.0950;12970 P002.0936;13116 P002.0945;13329 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-934863) 67108864, degreeTerms% "04497 1;04502 -1;16141 -1;16529 -1;16552 -2;17788 -2;17853 -1;21574 -1;21686 -1;22117 -1;22191 -2;22765 -2;22925 -1;23290 -1;21693 -1;22118 -1;22192 -2;22766 -2;22926 -1;23291 -1;23508 -1;23633 -1;23672 -2;23761 -2;23826 -1;23902 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04502 P002.0922;16141 R000.0166;16529 R000.0167;16552 R000.0168;17788 R000.0169;16552 R000.0170;17788 R000.0171;17853 R000.0172;21574 R000.0173;21686 R000.0174;22117 R000.0175;22191 R000.0176;22765 R000.0177;22191 R000.0178;22765 R000.0179;22925 R000.0180;23290 R000.0181;21693 R000.0182;22118 R000.0183;22192 R000.0184;22766 R000.0185;22192 R000.0186;22766 R000.0187;22926 R000.0188;23291 R000.0189;23508 R000.0190;23633 R000.0191;23672 R000.0192;23761 R000.0193;23672 R000.0194;23761 R000.0195;23826 R000.0196;23902 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-736065) 33554432, degreeTerms% "04497 1;04501 -1;16399 -1;16529 -1;17733 -2;17788 -2;21559 -1;21574 -1;22080 -1;22117 -1;22710 -2;22765 -2;23242 -1;23290 -1;22081 -1;22118 -1;22711 -2;22766 -2;23243 -1;23291 -1;23612 -1;23633 -1;23713 -2;23761 -2;23860 -1;23902 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04501 P002.0922;16399 R000.0198;16529 R000.0167;17733 R000.0199;17788 R000.0169;17733 R000.0200;17788 R000.0171;21559 R000.0201;21574 R000.0173;22080 R000.0202;22117 R000.0175;22710 R000.0203;22765 R000.0177;22710 R000.0204;22765 R000.0179;23242 R000.0205;23290 R000.0181;22081 R000.0206;22118 R000.0183;22711 R000.0207;22766 R000.0185;22711 R000.0208;22766 R000.0187;23243 R000.0209;23291 R000.0189;23612 R000.0210;23633 R000.0191;23713 R000.0211;23761 R000.0193;23713 R000.0212;23761 R000.0195;23860 R000.0213;23902 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-440785) 33554432, degreeTerms% "04497 1;04500 -1;16416 -1;16552 -1;17733 -1;17788 -1;17768 -1;17853 -1;21559 -1;21574 -1;22146 -1;22191 -1;22710 -1;22765 -1;22886 -1;22925 -1;23242 -1;23290 -1;22147 -1;22192 -1;22711 -1;22766 -1;22887 -1;22926 -1;23243 -1;23291 -1;23649 -1;23672 -1;23713 -1;23761 -1;23792 -1;23826 -1;23860 -1;23902 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04500 R000.0214;16416 R000.0215;16552 R000.0168;17733 R000.0199;17788 R000.0169;17768 R000.0216;17853 R000.0172;21559 R000.0201;21574 R000.0173;22146 R000.0217;22191 R000.0176;22710 R000.0203;22765 R000.0177;22886 R000.0218;22925 R000.0180;23242 R000.0205;23290 R000.0181;22147 R000.0219;22192 R000.0184;22711 R000.0207;22766 R000.0185;22887 R000.0220;22926 R000.0188;23243 R000.0209;23291 R000.0189;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23792 R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-440785) 33554432, degreeTerms% "04497 1;04500 -1;16416 -1;16552 -1;17733 -1;17788 -1;17768 -1;17853 -1;21559 -1;21574 -1;22146 -1;22191 -1;22710 -1;22765 -1;22886 -1;22925 -1;23242 -1;23290 -1;22147 -1;22192 -1;22711 -1;22766 -1;22887 -1;22926 -1;23243 -1;23291 -1;23649 -1;23672 -1;23713 -1;23761 -1;23792 -1;23826 -1;23860 -1;23902 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1103991) 67108864, degreeTerms% "04497 1;04499 -1;21622 -1;21686 -1;22080 -1;22117 -1;22146 -2;22191 -2;22710 -2;22765 -2;22886 -1;22925 -1;23242 -1;23290 -1;23483 -1;23508 -1;23612 -1;23633 -1;23649 -2;23672 -2;23713 -2;23761 -2;23792 -1;23826 -1;23860 -1;23902 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04499 P002.0922;21622 R000.0224;21686 R000.0174;22080 R000.0202;22117 R000.0175;22146 R000.0217;22191 R000.0176;22710 R000.0203;22765 R000.0177;22146 R000.0225;22191 R000.0178;22710 R000.0204;22765 R000.0179;22886 R000.0218;22925 R000.0180;23242 R000.0205;23290 R000.0181;23483 R000.0226;23508 R000.0190;23612 R000.0210;23633 R000.0191;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23649 R000.0227;23672 R000.0194;23713 R000.0212;23761 R000.0195;23792 R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-145113) 33554432, degreeTerms% "04497 1;04498 -1;21628 -1;21693 -1;22081 -1;22118 -1;22147 -2;22192 -2;22711 -2;22766 -2;22887 -1;22926 -1;23243 -1;23291 -1;23483 -1;23508 -1;23612 -1;23633 -1;23649 -2;23672 -2;23713 -2;23761 -2;23792 -1;23826 -1;23860 -1;23902 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04498 P002.0922;21628 R000.0228;21693 R000.0182;22081 R000.0206;22118 R000.0183;22147 R000.0219;22192 R000.0184;22711 R000.0207;22766 R000.0185;22147 R000.0229;22192 R000.0186;22711 R000.0208;22766 R000.0187;22887 R000.0220;22926 R000.0188;23243 R000.0209;23291 R000.0189;23483 R000.0226;23508 R000.0190;23612 R000.0210;23633 R000.0191;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23649 R000.0227;23672 R000.0194;23713 R000.0212;23761 R000.0195;23792 R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1774703) 67108864, degreeTerms% "00330 1;00331 -1;01884 -1;02443 -1;02570 -1;02824 -1;02646 -1;02947 -1;03128 -1;03374 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00331 P001.0481;01884 P001.0537;02443 P001.0527;02570 P001.0573;02824 P001.0528;02646 P001.0536;02947 P001.0529;03128 P001.0534;03374 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (168401) 33554432, degreeTerms% "00330 1;00350 -1;00909 -1;02443 -1;01485 -1;02824 -1;01559 -1;02947 -1;02310 -1;03374 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00350 P001.0481;00909 P001.0523;01485 P001.0524;01559 P001.0525;02310 P001.0526;02443 P001.0527;02824 P001.0528;02947 P001.0529;03374 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (681423) 67108864, degreeTerms% "00330 1;00340 -1;01143 -1;02570 -1;01485 -1;02824 -1;02067 -1;03128 -1;02310 -1;03374 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00340 P001.0481;01143 P001.0572;01485 P001.0524;02067 P001.0532;02310 P001.0526;02570 P001.0573;02824 P001.0528;03128 P001.0534;03374 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-134685) 33554432, degreeTerms% "00330 1;00334 -1;01185 -1;02646 -1;01559 -1;02947 -1;02067 -1;03128 -1;02310 -1;03374 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00334 P001.0481;01185 P001.0535;01559 P001.0525;02067 P001.0532;02310 P001.0526;02646 P001.0536;02947 P001.0529;03128 P001.0534;03374 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (33077) 2097152, degreeTerms% "01879 1;01884 -1;04508 -1;06093 -1;06234 -1;08683 -1;06255 -1;08697 -1;09117 -1;12048 -1;12295 -1;12345 -1;12524 -1;12603 -1;12552 -1;12681 -1;12977 -1;13336 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01884 P002.0921;04508 P002.0922;06093 P002.0923;06234 P002.0924;08683 P002.0925;06255 P002.0926;08697 P002.0927;09117 P002.0928;12048 P002.0929;12295 P002.0955;12345 P002.0931;12524 P002.0932;12603 P002.0933;12552 P002.0934;12681 P002.0935;12977 P002.0936;13336 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1155081) 67108864, degreeTerms% "01879 1;01883 -1;04762 -1;06093 -1;07106 -1;08683 -1;07139 -1;08697 -1;11958 -1;12048 -1;07228 -1;12345 -1;09815 -1;12603 -1;09913 -1;12681 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01883 P002.0921;04762 P002.0938;06093 P002.0923;07106 P002.0939;08683 P002.0925;07139 P002.0940;08697 P002.0927;11958 P002.0941;12048 P002.0929;07228 P002.0942;12345 P002.0931;09815 P002.0943;12603 P002.0933;09913 P002.0944;12681 P002.0935;13069 P002.0945;13336 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-971825) 33554432, degreeTerms% "01879 1;01882 -1;05092 -1;06234 -1;07106 -1;08683 -1;08562 -1;09117 -1;11958 -1;12048 -1;09515 -1;12524 -1;09815 -1;12603 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01882 P002.0921;05092 P002.0947;06234 P002.0924;07106 P002.0939;08683 P002.0925;08562 P002.0948;09117 P002.0928;11958 P002.0941;12048 P002.0929;09515 P002.0949;12524 P002.0932;09815 P002.0943;12603 P002.0933;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-220573) 8388608, degreeTerms% "01879 1;01881 -1;05190 -1;06255 -1;07139 -1;08697 -1;08562 -1;09117 -1;11958 -1;12048 -1;09543 -1;12552 -1;09913 -1;12681 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01881 P002.0921;05190 P002.0956;06255 P002.0926;07139 P002.0940;08697 P002.0927;08562 P002.0948;09117 P002.0928;11958 P002.0941;12048 P002.0929;09543 P002.0952;12552 P002.0934;09913 P002.0944;12681 P002.0935;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1856875) 67108864, degreeTerms% "01879 1;01880 -1;06039 -1;12295 -1;07228 -1;12345 -1;09515 -1;12524 -1;09815 -1;12603 -1;09543 -1;12552 -1;09913 -1;12681 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01880 P002.0921;06039 P002.0951;12295 P002.0955;07228 P002.0942;12345 P002.0931;09515 P002.0949;12524 P002.0932;09815 P002.0943;12603 P002.0933;09543 P002.0952;12552 P002.0934;09913 P002.0944;12681 P002.0935;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3181679) 67108864, degreeTerms% "04503 1;04508 -1;16142 -1;16530 -1;16553 -1;17789 -1;16556 -1;17791 -1;17855 -1;21576 -1;21695 -2;22121 -2;22195 -2;22770 -2;22197 -2;22771 -2;22930 -2;23295 -2;23510 -1;23636 -1;23675 -1;23762 -1;23677 -1;23763 -1;23827 -1;23903 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04508 P002.0922;16142 R000.0166;16530 R000.0167;16553 R000.0168;17789 R000.0169;16556 R000.0170;17791 R000.0171;17855 R000.0172;21576 R000.0173;21695 R000.0174;22121 R000.0175;22195 R000.0176;22770 R000.0177;22197 R000.0178;22771 R000.0179;22930 R000.0180;23295 R000.0181;21695 R000.0182;22121 R000.0183;22195 R000.0184;22770 R000.0185;22197 R000.0186;22771 R000.0187;22930 R000.0188;23295 R000.0189;23510 R000.0190;23636 R000.0191;23675 R000.0192;23762 R000.0193;23677 R000.0194;23763 R000.0195;23827 R000.0196;23903 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1598821) 67108864, degreeTerms% "04503 1;04507 -1;16400 -1;16530 -1;17734 -1;17789 -1;17735 -1;17791 -1;21560 -1;21576 -1;22084 -2;22121 -2;22715 -2;22770 -2;22716 -2;22771 -2;23247 -2;23295 -2;23615 -1;23636 -1;23714 -1;23762 -1;23715 -1;23763 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04507 P002.0922;16400 R000.0198;16530 R000.0167;17734 R000.0199;17789 R000.0169;17735 R000.0200;17791 R000.0171;21560 R000.0201;21576 R000.0173;22084 R000.0202;22121 R000.0175;22715 R000.0203;22770 R000.0177;22716 R000.0204;22771 R000.0179;23247 R000.0205;23295 R000.0181;22084 R000.0206;22121 R000.0183;22715 R000.0207;22770 R000.0185;22716 R000.0208;22771 R000.0187;23247 R000.0209;23295 R000.0189;23615 R000.0210;23636 R000.0191;23714 R000.0211;23762 R000.0193;23715 R000.0212;23763 R000.0195;23861 R000.0213;23903 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-163443) 8388608, degreeTerms% "04503 1;04506 -1;16417 -1;16553 -1;17734 -1;17789 -1;17770 -1;17855 -1;21560 -1;21576 -1;22150 -2;22195 -2;22715 -2;22770 -2;22891 -2;22930 -2;23247 -2;23295 -2;23652 -1;23675 -1;23714 -1;23762 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04506 P002.0922;16417 R000.0215;16553 R000.0168;17734 R000.0199;17789 R000.0169;17770 R000.0216;17855 R000.0172;21560 R000.0201;21576 R000.0173;22150 R000.0217;22195 R000.0176;22715 R000.0203;22770 R000.0177;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;22150 R000.0219;22195 R000.0184;22715 R000.0207;22770 R000.0185;22891 R000.0220;22930 R000.0188;23247 R000.0209;23295 R000.0189;23652 R000.0221;23675 R000.0192;23714 R000.0211;23762 R000.0193;23793 R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351263) 67108864, degreeTerms% "04503 1;04505 -1;16420 -1;16556 -1;17735 -1;17791 -1;17770 -1;17855 -1;21560 -1;21576 -1;22152 -2;22197 -2;22716 -2;22771 -2;22891 -2;22930 -2;23247 -2;23295 -2;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04505 P002.0922;16420 R000.0230;16556 R000.0170;17735 R000.0200;17791 R000.0171;17770 R000.0216;17855 R000.0172;21560 R000.0201;21576 R000.0173;22152 R000.0225;22197 R000.0178;22716 R000.0204;22771 R000.0179;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;22152 R000.0229;22197 R000.0186;22716 R000.0208;22771 R000.0187;22891 R000.0220;22930 R000.0188;23247 R000.0209;23295 R000.0189;23654 R000.0227;23677 R000.0194;23715 R000.0212;23763 R000.0195;23793 R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-879895) 33554432, degreeTerms% "04503 1;04504 -1;21630 -1;21695 -1;22084 -1;22121 -1;22150 -1;22195 -1;22715 -1;22770 -1;22152 -1;22197 -1;22716 -1;22771 -1;22891 -1;22930 -1;23247 -1;23295 -1;23485 -1;23510 -1;23615 -1;23636 -1;23652 -1;23675 -1;23714 -1;23762 -1;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04504 R000.0223;21630 R000.0224;21695 R000.0174;22084 R000.0202;22121 R000.0175;22150 R000.0217;22195 R000.0176;22715 R000.0203;22770 R000.0177;22152 R000.0225;22197 R000.0178;22716 R000.0204;22771 R000.0179;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;23485 R000.0226;23510 R000.0190;23615 R000.0210;23636 R000.0191;23652 R000.0221;23675 R000.0192;23714 R000.0211;23762 R000.0193;23654 R000.0227;23677 R000.0194;23715 R000.0212;23763 R000.0195;23793 R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-879895) 33554432, degreeTerms% "04503 1;04504 -1;21630 -1;21695 -1;22084 -1;22121 -1;22150 -1;22195 -1;22715 -1;22770 -1;22152 -1;22197 -1;22716 -1;22771 -1;22891 -1;22930 -1;23247 -1;23295 -1;23485 -1;23510 -1;23615 -1;23636 -1;23652 -1;23675 -1;23714 -1;23762 -1;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-59555) 33554432, degreeTerms% "00424 1;00425 -1;01900 -1;02487 -1;02680 -2;02984 -2;03248 -1;03494 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00425 P001.0481;01900 P001.0537;02487 P001.0577;02680 P001.0573;02984 P001.0528;02680 P001.0536;02984 P001.0570;03248 P001.0534;03494 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2869) 262144, degreeTerms% "00424 1;00437 -1;00974 -1;02487 -1;01638 -2;02984 -2;02374 -1;03494 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00437 P001.0481;00974 P001.0523;01638 P001.0524;01638 P001.0525;02374 P001.0526;02487 P001.0577;02984 P001.0528;02984 P001.0570;03494 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2694389) 67108864, degreeTerms% "00424 1;00428 -1;01222 -1;02680 -1;01638 -1;02984 -1;02167 -1;03248 -1;02374 -1;03494 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00428 P001.0571;01222 P001.0531;01638 P001.0524;02167 P001.0532;02374 P001.0526;02680 P001.0573;02984 P001.0528;03248 P001.0534;03494 P001.0530"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (2694389) 67108864, degreeTerms% "00424 1;00428 -1;01222 -1;02680 -1;01638 -1;02984 -1;02167 -1;03248 -1;02374 -1;03494 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4575327) 67108864, degreeTerms% "01896 1;01900 -1;04513 -1;06105 -1;06241 -2;08711 -2;09110 -1;12061 -1;12325 -1;12387 -1;12562 -2;12692 -2;12983 -1;13342 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01900 P002.0921;04513 P002.0922;06105 P002.0923;06241 P002.0924;08711 P002.0925;06241 P002.0926;08711 P002.0927;09110 P002.0928;12061 P002.0929;12325 P002.0955;12387 P002.0931;12562 P002.0932;12692 P002.0933;12562 P002.0934;12692 P002.0935;12983 P002.0936;13342 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-176425) 8388608, degreeTerms% "01896 1;01899 -1;04780 -1;06105 -1;07146 -2;08711 -2;11964 -1;12061 -1;07271 -1;12387 -1;09927 -2;12692 -2;13122 -1;13342 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01899 P002.0921;04780 P002.0938;06105 P002.0923;07146 P002.0939;08711 P002.0925;07146 P002.0940;08711 P002.0927;11964 P002.0941;12061 P002.0929;07271 P002.0942;12387 P002.0931;09927 P002.0943;12692 P002.0933;09927 P002.0944;12692 P002.0935;13122 P002.0945;13342 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-40193) 8388608, degreeTerms% "01896 1;01898 -1;05127 -1;06241 -1;07146 -1;08711 -1;08555 -1;09110 -1;11964 -1;12061 -1;09555 -1;12562 -1;09927 -1;12692 -1;12813 -1;12983 -1;13122 -1;13342 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01898 P002.0946;05127 P002.0947;06241 P002.0924;07146 P002.0939;08711 P002.0925;08555 P002.0948;09110 P002.0928;11964 P002.0941;12061 P002.0929;09555 P002.0949;12562 P002.0932;09927 P002.0943;12692 P002.0933;12813 P002.0950;12983 P002.0936;13122 P002.0945;13342 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-40193) 8388608, degreeTerms% "01896 1;01898 -1;05127 -1;06241 -1;07146 -1;08711 -1;08555 -1;09110 -1;11964 -1;12061 -1;09555 -1;12562 -1;09927 -1;12692 -1;12813 -1;12983 -1;13122 -1;13342 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2746689) 67108864, degreeTerms% "01896 1;01897 -1;06059 -1;12325 -1;07271 -1;12387 -1;09555 -2;12562 -2;09927 -2;12692 -2;12813 -1;12983 -1;13122 -1;13342 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01897 P002.0921;06059 P002.0951;12325 P002.0955;07271 P002.0942;12387 P002.0931;09555 P002.0949;12562 P002.0932;09927 P002.0943;12692 P002.0933;09555 P002.0952;12562 P002.0934;09927 P002.0944;12692 P002.0935;12813 P002.0950;12983 P002.0936;13122 P002.0945;13342 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (143303) 16777216, degreeTerms% "04509 1;04513 -1;16143 -1;16532 -1;16554 -2;17793 -2;17854 -1;21578 -1;21696 -2;22122 -2;22196 -4;22772 -4;22929 -2;23296 -2;23511 -1;23637 -1;23676 -2;23764 -2;23828 -1;23904 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04513 P002.0922;16143 R000.0166;16532 R000.0167;16554 R000.0168;17793 R000.0169;16554 R000.0170;17793 R000.0171;17854 R000.0172;21578 R000.0173;21696 R000.0174;22122 R000.0175;22196 R000.0176;22772 R000.0177;22196 R000.0178;22772 R000.0179;22929 R000.0180;23296 R000.0181;21696 R000.0182;22122 R000.0183;22196 R000.0184;22772 R000.0185;22196 R000.0186;22772 R000.0187;22929 R000.0188;23296 R000.0189;23511 R000.0190;23637 R000.0191;23676 R000.0192;23764 R000.0193;23676 R000.0194;23764 R000.0195;23828 R000.0196;23904 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-146493) 33554432, degreeTerms% "04509 1;04512 -1;16402 -1;16532 -1;17736 -2;17793 -2;21561 -1;21578 -1;22085 -2;22122 -2;22717 -4;22772 -4;23248 -2;23296 -2;23616 -1;23637 -1;23716 -2;23764 -2;23862 -1;23904 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04512 P002.0922;16402 R000.0198;16532 R000.0167;17736 R000.0199;17793 R000.0169;17736 R000.0200;17793 R000.0171;21561 R000.0201;21578 R000.0173;22085 R000.0202;22122 R000.0175;22717 R000.0203;22772 R000.0177;22717 R000.0204;22772 R000.0179;23248 R000.0205;23296 R000.0181;22085 R000.0206;22122 R000.0183;22717 R000.0207;22772 R000.0185;22717 R000.0208;22772 R000.0187;23248 R000.0209;23296 R000.0189;23616 R000.0210;23637 R000.0191;23716 R000.0211;23764 R000.0193;23716 R000.0212;23764 R000.0195;23862 R000.0213;23904 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-486311) 67108864, degreeTerms% "04509 1;04511 -1;16418 -1;16554 -1;17736 -1;17793 -1;17769 -1;17854 -1;21561 -1;21578 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -2;22929 -2;23248 -2;23296 -2;23653 -1;23676 -1;23716 -1;23764 -1;23794 -1;23828 -1;23862 -1;23904 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04511 R000.0214;16418 R000.0215;16554 R000.0168;17736 R000.0199;17793 R000.0169;17769 R000.0216;17854 R000.0172;21561 R000.0201;21578 R000.0173;22151 R000.0217;22196 R000.0176;22717 R000.0203;22772 R000.0177;22890 R000.0218;22929 R000.0180;23248 R000.0205;23296 R000.0181;22151 R000.0219;22196 R000.0184;22717 R000.0207;22772 R000.0185;22890 R000.0220;22929 R000.0188;23248 R000.0209;23296 R000.0189;23653 R000.0221;23676 R000.0192;23716 R000.0211;23764 R000.0193;23794 R000.0222;23828 R000.0196;23862 R000.0213;23904 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-486311) 67108864, degreeTerms% "04509 1;04511 -1;16418 -1;16554 -1;17736 -1;17793 -1;17769 -1;17854 -1;21561 -1;21578 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -2;22929 -2;23248 -2;23296 -2;23653 -1;23676 -1;23716 -1;23764 -1;23794 -1;23828 -1;23862 -1;23904 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-452457) 33554432, degreeTerms% "04509 1;04510 -1;21631 -1;21696 -1;22085 -1;22122 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -1;22929 -1;23248 -1;23296 -1;23486 -1;23511 -1;23616 -1;23637 -1;23653 -2;23676 -2;23716 -2;23764 -2;23794 -1;23828 -1;23862 -1;23904 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04510 R000.0223;21631 R000.0224;21696 R000.0174;22085 R000.0202;22122 R000.0175;22151 R000.0217;22196 R000.0176;22717 R000.0203;22772 R000.0177;22151 R000.0225;22196 R000.0178;22717 R000.0204;22772 R000.0179;22890 R000.0218;22929 R000.0180;23248 R000.0205;23296 R000.0181;23486 R000.0226;23511 R000.0190;23616 R000.0210;23637 R000.0191;23653 R000.0221;23676 R000.0192;23716 R000.0211;23764 R000.0193;23653 R000.0227;23676 R000.0194;23716 R000.0212;23764 R000.0195;23794 R000.0222;23828 R000.0196;23862 R000.0213;23904 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-452457) 33554432, degreeTerms% "04509 1;04510 -1;21631 -1;21696 -1;22085 -1;22122 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -1;22929 -1;23248 -1;23296 -1;23486 -1;23511 -1;23616 -1;23637 -1;23653 -2;23676 -2;23716 -2;23764 -2;23794 -1;23828 -1;23862 -1;23904 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1010831) 16777216, degreeTerms% "01912 1;01916 -1;04519 -1;06142 -1;06304 -2;08767 -2;09129 -1;12066 -1;12291 -1;12438 -1;12572 -2;12740 -2;12989 -1;13348 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01916 P002.0921;04519 P002.0922;06142 P002.0923;06304 P002.0924;08767 P002.0925;06304 P002.0926;08767 P002.0927;09129 P002.0928;12066 P002.0929;12291 P002.0930;12438 P002.0931;12572 P002.0953;12740 P002.0957;12572 P002.0954;12740 P002.0958;12989 P002.0936;13348 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-271845) 33554432, degreeTerms% "01912 1;01915 -1;04838 -1;06142 -1;07212 -2;08767 -2;11969 -1;12066 -1;07277 -1;12438 -1;10046 -2;12740 -2;13128 -1;13348 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01915 P002.0921;04838 P002.0938;06142 P002.0923;07212 P002.0939;08767 P002.0925;07212 P002.0940;08767 P002.0927;11969 P002.0941;12066 P002.0929;07277 P002.0942;12438 P002.0931;10046 P002.0943;12740 P002.0957;10046 P002.0944;12740 P002.0958;13128 P002.0945;13348 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-82853) 16777216, degreeTerms% "01912 1;01914 -1;05197 -1;06304 -1;07212 -1;08767 -1;08575 -1;09129 -1;11969 -1;12066 -1;09603 -1;12572 -1;10046 -1;12740 -1;12819 -1;12989 -1;13128 -1;13348 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01914 P002.0946;05197 P002.0947;06304 P002.0924;07212 P002.0939;08767 P002.0925;08575 P002.0948;09129 P002.0928;11969 P002.0941;12066 P002.0929;09603 P003.0960;12572 P002.0953;10046 P002.0943;12740 P002.0957;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-82853) 16777216, degreeTerms% "01912 1;01914 -1;05197 -1;06304 -1;07212 -1;08767 -1;08575 -1;09129 -1;11969 -1;12066 -1;09603 -1;12572 -1;10046 -1;12740 -1;12819 -1;12989 -1;13128 -1;13348 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01914 P002.0946;05197 P002.0947;06304 P002.0924;07212 P002.0939;08767 P002.0925;08575 P002.0948;09129 P002.0928;11969 P002.0941;12066 P002.0929;09603 P003.0960;12572 P002.0953;10046 P002.0943;12740 P002.0957;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-554407) 8388608, degreeTerms% "01912 1;01913 -1;05970 -1;12291 -1;07277 -1;12438 -1;09603 -2;12572 -2;10046 -2;12740 -2;12819 -1;12989 -1;13128 -1;13348 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01913 P002.0921;05970 P002.0951;12291 P002.0930;07277 P002.0942;12438 P002.0931;09603 P003.0960;12572 P002.0953;10046 P002.0943;12740 P002.0957;09603 P003.0962;12572 P002.0954;10046 P002.0944;12740 P002.0958;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-393061) 33554432, degreeTerms% "04514 1;04519 -1;16144 -1;16538 -1;16563 -2;17801 -2;17857 -1;21579 -1;21685 -1;22123 -1;22198 -2;22773 -2;22931 -1;23297 -1;21697 -1;22129 -1;22205 -2;22781 -2;22937 -1;23304 -1;23512 -1;23638 -1;23678 -2;23765 -2;23829 -1;23905 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04519 P002.0922;16144 R000.0166;16538 R000.0167;16563 R000.0168;17801 R000.0169;16563 R000.0170;17801 R000.0171;17857 R000.0172;21579 R000.0173;21685 R000.0174;22123 R000.0175;22198 R000.0176;22773 R000.0177;22198 R000.0178;22773 R000.0179;22931 R000.0180;23297 R000.0181;21697 R000.0182;22129 R000.0183;22205 R000.0184;22781 R000.0185;22205 R000.0186;22781 R000.0187;22937 R000.0188;23304 R000.0189;23512 R000.0190;23638 R000.0191;23678 R000.0192;23765 R000.0193;23678 R000.0194;23765 R000.0195;23829 R000.0196;23905 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2282857) 33554432, degreeTerms% "04514 1;04518 -1;16403 -1;16538 -1;17737 -2;17801 -2;21562 -1;21579 -1;22086 -1;22123 -1;22718 -2;22773 -2;23249 -1;23297 -1;22092 -1;22129 -1;22726 -2;22781 -2;23256 -1;23304 -1;23617 -1;23638 -1;23717 -2;23765 -2;23863 -1;23905 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04518 P002.0922;16403 R000.0198;16538 R000.0167;17737 R000.0199;17801 R000.0169;17737 R000.0200;17801 R000.0171;21562 R000.0201;21579 R000.0173;22086 R000.0202;22123 R000.0175;22718 R000.0203;22773 R000.0177;22718 R000.0204;22773 R000.0179;23249 R000.0205;23297 R000.0181;22092 R000.0206;22129 R000.0183;22726 R000.0207;22781 R000.0185;22726 R000.0208;22781 R000.0187;23256 R000.0209;23304 R000.0189;23617 R000.0210;23638 R000.0191;23717 R000.0211;23765 R000.0193;23717 R000.0212;23765 R000.0195;23863 R000.0213;23905 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (461087) 16777216, degreeTerms% "04514 1;04517 -1;16421 -1;16563 -1;17737 -1;17801 -1;17772 -1;17857 -1;21562 -1;21579 -1;22153 -1;22198 -1;22718 -1;22773 -1;22892 -1;22931 -1;23249 -1;23297 -1;22160 -1;22205 -1;22726 -1;22781 -1;22898 -1;22937 -1;23256 -1;23304 -1;23655 -1;23678 -1;23717 -1;23765 -1;23795 -1;23829 -1;23863 -1;23905 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04517 R000.0214;16421 R000.0215;16563 R000.0168;17737 R000.0199;17801 R000.0169;17772 R000.0216;17857 R000.0172;21562 R000.0201;21579 R000.0173;22153 R000.0217;22198 R000.0176;22718 R000.0203;22773 R000.0177;22892 R000.0218;22931 R000.0180;23249 R000.0205;23297 R000.0181;22160 R000.0219;22205 R000.0184;22726 R000.0207;22781 R000.0185;22898 R000.0220;22937 R000.0188;23256 R000.0209;23304 R000.0189;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23795 R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (461087) 16777216, degreeTerms% "04514 1;04517 -1;16421 -1;16563 -1;17737 -1;17801 -1;17772 -1;17857 -1;21562 -1;21579 -1;22153 -1;22198 -1;22718 -1;22773 -1;22892 -1;22931 -1;23249 -1;23297 -1;22160 -1;22205 -1;22726 -1;22781 -1;22898 -1;22937 -1;23256 -1;23304 -1;23655 -1;23678 -1;23717 -1;23765 -1;23795 -1;23829 -1;23863 -1;23905 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4648497) 67108864, degreeTerms% "04514 1;04516 -1;21621 -1;21685 -1;22086 -1;22123 -1;22153 -2;22198 -2;22718 -2;22773 -2;22892 -1;22931 -1;23249 -1;23297 -1;23487 -1;23512 -1;23617 -1;23638 -1;23655 -2;23678 -2;23717 -2;23765 -2;23795 -1;23829 -1;23863 -1;23905 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04516 P002.0922;21621 R000.0224;21685 R000.0174;22086 R000.0202;22123 R000.0175;22153 R000.0217;22198 R000.0176;22718 R000.0203;22773 R000.0177;22153 R000.0225;22198 R000.0178;22718 R000.0204;22773 R000.0179;22892 R000.0218;22931 R000.0180;23249 R000.0205;23297 R000.0181;23487 R000.0226;23512 R000.0190;23617 R000.0210;23638 R000.0191;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23655 R000.0227;23678 R000.0194;23717 R000.0212;23765 R000.0195;23795 R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-441065) 16777216, degreeTerms% "04514 1;04515 -1;21632 -1;21697 -1;22092 -1;22129 -1;22160 -2;22205 -2;22726 -2;22781 -2;22898 -1;22937 -1;23256 -1;23304 -1;23487 -1;23512 -1;23617 -1;23638 -1;23655 -2;23678 -2;23717 -2;23765 -2;23795 -1;23829 -1;23863 -1;23905 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04515 P002.0922;21632 R000.0228;21697 R000.0182;22092 R000.0206;22129 R000.0183;22160 R000.0219;22205 R000.0184;22726 R000.0207;22781 R000.0185;22160 R000.0229;22205 R000.0186;22726 R000.0208;22781 R000.0187;22898 R000.0220;22937 R000.0188;23256 R000.0209;23304 R000.0189;23487 R000.0226;23512 R000.0190;23617 R000.0210;23638 R000.0191;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23655 R000.0227;23678 R000.0194;23717 R000.0212;23765 R000.0195;23795 R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3518695) 67108864, degreeTerms% "04520 1;04524 -1;16145 -1;16539 -1;16564 -2;17802 -2;17858 -1;21580 -1;21688 -2;22124 -2;22199 -4;22774 -4;22932 -2;23298 -2;23513 -1;23639 -1;23679 -2;23766 -2;23830 -1;23906 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04524 P002.0922;16145 R000.0166;16539 R000.0167;16564 R000.0168;17802 R000.0169;16564 R000.0170;17802 R000.0171;17858 R000.0172;21580 R000.0173;21688 R000.0174;22124 R000.0175;22199 R000.0176;22774 R000.0177;22199 R000.0178;22774 R000.0179;22932 R000.0180;23298 R000.0181;21688 R000.0182;22124 R000.0183;22199 R000.0184;22774 R000.0185;22199 R000.0186;22774 R000.0187;22932 R000.0188;23298 R000.0189;23513 R000.0190;23639 R000.0191;23679 R000.0192;23766 R000.0193;23679 R000.0194;23766 R000.0195;23830 R000.0196;23906 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (347325) 33554432, degreeTerms% "04520 1;04523 -1;16404 -1;16539 -1;17738 -2;17802 -2;21563 -1;21580 -1;22087 -2;22124 -2;22719 -4;22774 -4;23250 -2;23298 -2;23618 -1;23639 -1;23718 -2;23766 -2;23864 -1;23906 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04523 P002.0922;16404 R000.0198;16539 R000.0167;17738 R000.0199;17802 R000.0169;17738 R000.0200;17802 R000.0171;21563 R000.0201;21580 R000.0173;22087 R000.0202;22124 R000.0175;22719 R000.0203;22774 R000.0177;22719 R000.0204;22774 R000.0179;23250 R000.0205;23298 R000.0181;22087 R000.0206;22124 R000.0183;22719 R000.0207;22774 R000.0185;22719 R000.0208;22774 R000.0187;23250 R000.0209;23298 R000.0189;23618 R000.0210;23639 R000.0191;23718 R000.0211;23766 R000.0193;23718 R000.0212;23766 R000.0195;23864 R000.0213;23906 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1269079) 67108864, degreeTerms% "04520 1;04522 -1;16422 -1;16564 -1;17738 -1;17802 -1;17773 -1;17858 -1;21563 -1;21580 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -2;22932 -2;23250 -2;23298 -2;23656 -1;23679 -1;23718 -1;23766 -1;23796 -1;23830 -1;23864 -1;23906 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04522 R000.0214;16422 R000.0215;16564 R000.0168;17738 R000.0199;17802 R000.0169;17773 R000.0216;17858 R000.0172;21563 R000.0201;21580 R000.0173;22154 R000.0217;22199 R000.0176;22719 R000.0203;22774 R000.0177;22893 R000.0218;22932 R000.0180;23250 R000.0205;23298 R000.0181;22154 R000.0219;22199 R000.0184;22719 R000.0207;22774 R000.0185;22893 R000.0220;22932 R000.0188;23250 R000.0209;23298 R000.0189;23656 R000.0221;23679 R000.0192;23718 R000.0211;23766 R000.0193;23796 R000.0222;23830 R000.0196;23864 R000.0213;23906 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1269079) 67108864, degreeTerms% "04520 1;04522 -1;16422 -1;16564 -1;17738 -1;17802 -1;17773 -1;17858 -1;21563 -1;21580 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -2;22932 -2;23250 -2;23298 -2;23656 -1;23679 -1;23718 -1;23766 -1;23796 -1;23830 -1;23864 -1;23906 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (932375) 67108864, degreeTerms% "04520 1;04521 -1;21623 -1;21688 -1;22087 -1;22124 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -1;22932 -1;23250 -1;23298 -1;23488 -1;23513 -1;23618 -1;23639 -1;23656 -2;23679 -2;23718 -2;23766 -2;23796 -1;23830 -1;23864 -1;23906 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04521 R000.0223;21623 R000.0224;21688 R000.0174;22087 R000.0202;22124 R000.0175;22154 R000.0217;22199 R000.0176;22719 R000.0203;22774 R000.0177;22154 R000.0225;22199 R000.0178;22719 R000.0204;22774 R000.0179;22893 R000.0218;22932 R000.0180;23250 R000.0205;23298 R000.0181;23488 R000.0226;23513 R000.0190;23618 R000.0210;23639 R000.0191;23656 R000.0221;23679 R000.0192;23718 R000.0211;23766 R000.0193;23656 R000.0227;23679 R000.0194;23718 R000.0212;23766 R000.0195;23796 R000.0222;23830 R000.0196;23864 R000.0213;23906 R000.0197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (932375) 67108864, degreeTerms% "04520 1;04521 -1;21623 -1;21688 -1;22087 -1;22124 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -1;22932 -1;23250 -1;23298 -1;23488 -1;23513 -1;23618 -1;23639 -1;23656 -2;23679 -2;23718 -2;23766 -2;23796 -1;23830 -1;23864 -1;23906 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1325385) 16777216, degreeTerms% "01932 1;01937 -1;04531 -1;06149 -1;06311 -1;08774 -1;06332 -1;08788 -1;09141 -1;12078 -1;12312 -1;12369 -1;12542 -1;12642 -1;12584 -1;12731 -1;12996 -1;13355 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01937 P002.0921;04531 P002.0922;06149 P002.0923;06311 P002.0924;08774 P002.0925;06332 P002.0926;08788 P002.0927;09141 P002.0928;12078 P002.0929;12312 P002.0955;12369 P002.0931;12542 P003.0963;12642 P002.0933;12584 P002.0934;12731 P002.0935;12996 P002.0936;13355 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2714211) 67108864, degreeTerms% "01932 1;01936 -1;04807 -1;06149 -1;07126 -1;08774 -1;07186 -1;08788 -1;11975 -1;12078 -1;07235 -1;12369 -1;09850 -1;12642 -1;09976 -1;12731 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01936 P002.0921;04807 P002.0938;06149 P002.0923;07126 P002.0939;08774 P002.0925;07186 P002.0940;08788 P002.0927;11975 P002.0941;12078 P002.0929;07235 P002.0942;12369 P002.0931;09850 P002.0943;12642 P002.0933;09976 P002.0944;12731 P002.0935;13083 P002.0945;13355 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03376
end

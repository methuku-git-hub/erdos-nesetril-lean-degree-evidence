module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part017
public import ENReplay.Keys.P015
public import ENReplay.Keys.P020
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P030
public import ENReplay.Keys.P041

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-551099) 67108864, degreeTerms% "02006 1;02010 -1;04814 -1;06188 -1;07120 -1;08837 -1;07172 -1;08886 -1;12000 -1;12131 -1;07241 -1;12356 -1;09836 -1;12624 -1;09962 -1;12720 -1;13099 -1;13381 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02010 P002.0921;04814 P002.0938;06188 P002.0923;07120 P002.0939;08837 P002.0925;07172 P002.0940;08886 P002.0927;12000 P002.0941;12131 P002.0929;07241 R000.0232;12356 R000.0231;09836 P002.0943;12624 P002.0933;09962 P002.0944;12720 P002.0935;13099 P002.0945;13381 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2213671) 67108864, degreeTerms% "02006 1;02009 -1;05078 -1;06346 -1;07120 -1;08837 -1;08608 -1;09153 -1;12000 -1;12131 -1;09523 -1;12532 -1;09836 -1;12624 -1;12790 -1;13022 -1;13099 -1;13381 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02009 P002.0921;05078 P002.0947;06346 P002.0924;07120 P002.0939;08837 P002.0925;08608 P002.0948;09153 P002.0928;12000 P002.0941;12131 P002.0929;09523 P003.0960;12532 P003.0963;09836 P002.0943;12624 P002.0933;12790 P002.0950;13022 P002.0936;13099 P002.0945;13381 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10919) 67108864, degreeTerms% "02006 1;02008 -1;05141 -1;06381 -1;07172 -1;08886 -1;08608 -1;09153 -1;12000 -1;12131 -1;09583 -1;12576 -1;09962 -1;12720 -1;12790 -1;13022 -1;13099 -1;13381 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02008 P002.0921;05141 P002.0956;06381 P002.0926;07172 P002.0940;08886 P002.0927;08608 P002.0948;09153 P002.0928;12000 P002.0941;12131 P002.0929;09583 P002.0952;12576 P002.0934;09962 P002.0944;12720 P002.0935;12790 P002.0950;13022 P002.0936;13099 P002.0945;13381 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-332179) 16777216, degreeTerms% "02006 1;02007 -1;06046 -1;12306 -1;07241 -1;12356 -1;09523 -1;12532 -1;09836 -1;12624 -1;09583 -1;12576 -1;09962 -1;12720 -1;12790 -1;13022 -1;13099 -1;13381 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02007 P002.0921;06046 P002.0951;12306 P002.0955;07241 R000.0232;12356 R000.0231;09523 P003.0960;12532 P003.0963;09836 P002.0943;12624 P002.0933;09583 P002.0952;12576 P002.0934;09962 P002.0944;12720 P002.0935;12790 P002.0950;13022 P002.0936;13099 P002.0945;13381 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-831081) 67108864, degreeTerms% "04549 1;04554 -1;16150 -1;16546 -1;16570 -1;17812 -1;16575 -1;17819 -1;17862 -1;21591 -1;21706 -2;22143 -2;22221 -2;22805 -2;22224 -2;22807 -2;22952 -2;23326 -2;23524 -1;23646 -1;23686 -1;23772 -1;23688 -1;23774 -1;23835 -1;23911 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04554 P002.0922;16150 R000.0166;16546 R000.0167;16570 R000.0168;17812 R000.0169;16575 R000.0170;17819 R000.0171;17862 R000.0172;21591 R000.0173;21706 R000.0174;22143 R000.0175;22221 R000.0176;22805 R000.0177;22224 R000.0178;22807 R000.0179;22952 R000.0180;23326 R000.0181;21706 R000.0182;22143 R000.0183;22221 R000.0184;22805 R000.0185;22224 R000.0186;22807 R000.0187;22952 R000.0188;23326 R000.0189;23524 R000.0190;23646 R000.0191;23686 R000.0192;23772 R000.0193;23688 R000.0194;23774 R000.0195;23835 R000.0196;23911 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (269243) 67108864, degreeTerms% "04549 1;04553 -1;16411 -1;16546 -1;17744 -1;17812 -1;17747 -1;17819 -1;21568 -1;21591 -1;22106 -2;22143 -2;22750 -2;22805 -2;22752 -2;22807 -2;23278 -2;23326 -2;23625 -1;23646 -1;23724 -1;23772 -1;23726 -1;23774 -1;23869 -1;23911 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04553 P002.0922;16411 R000.0198;16546 R000.0167;17744 R000.0199;17812 R000.0169;17747 R000.0200;17819 R000.0171;21568 R000.0201;21591 R000.0173;22106 R000.0202;22143 R000.0175;22750 R000.0203;22805 R000.0177;22752 R000.0204;22807 R000.0179;23278 R000.0205;23326 R000.0181;22106 R000.0206;22143 R000.0183;22750 R000.0207;22805 R000.0185;22752 R000.0208;22807 R000.0187;23278 R000.0209;23326 R000.0189;23625 R000.0210;23646 R000.0191;23724 R000.0211;23772 R000.0193;23726 R000.0212;23774 R000.0195;23869 R000.0213;23911 R000.0197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2689) 8388608, degreeTerms% "04549 1;04552 -1;16428 -1;16570 -1;17744 -1;17812 -1;17778 -1;17862 -1;21568 -1;21591 -1;22176 -2;22221 -2;22750 -2;22805 -2;22913 -2;22952 -2;23278 -2;23326 -2;23663 -1;23686 -1;23724 -1;23772 -1;23801 -1;23835 -1;23869 -1;23911 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04552 P002.0922;16428 R000.0215;16570 R000.0168;17744 R000.0199;17812 R000.0169;17778 R000.0216;17862 R000.0172;21568 R000.0201;21591 R000.0173;22176 R000.0217;22221 R000.0176;22750 R000.0203;22805 R000.0177;22913 R000.0218;22952 R000.0180;23278 R000.0205;23326 R000.0181;22176 R000.0219;22221 R000.0184;22750 R000.0207;22805 R000.0185;22913 R000.0220;22952 R000.0188;23278 R000.0209;23326 R000.0189;23663 R000.0221;23686 R000.0192;23724 R000.0211;23772 R000.0193;23801 R000.0222;23835 R000.0196;23869 R000.0213;23911 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (150183) 8388608, degreeTerms% "04549 1;04551 -1;16433 -1;16575 -1;17747 -1;17819 -1;17778 -1;17862 -1;21568 -1;21591 -1;22179 -2;22224 -2;22752 -2;22807 -2;22913 -2;22952 -2;23278 -2;23326 -2;23665 -1;23688 -1;23726 -1;23774 -1;23801 -1;23835 -1;23869 -1;23911 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04551 P002.0922;16433 R000.0230;16575 R000.0170;17747 R000.0200;17819 R000.0171;17778 R000.0216;17862 R000.0172;21568 R000.0201;21591 R000.0173;22179 R000.0225;22224 R000.0178;22752 R000.0204;22807 R000.0179;22913 R000.0218;22952 R000.0180;23278 R000.0205;23326 R000.0181;22179 R000.0229;22224 R000.0186;22752 R000.0208;22807 R000.0187;22913 R000.0220;22952 R000.0188;23278 R000.0209;23326 R000.0189;23665 R000.0227;23688 R000.0194;23726 R000.0212;23774 R000.0195;23801 R000.0222;23835 R000.0196;23869 R000.0213;23911 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-391825) 67108864, degreeTerms% "04549 1;04550 -1;21641 -1;21706 -1;22106 -1;22143 -1;22176 -1;22221 -1;22750 -1;22805 -1;22179 -1;22224 -1;22752 -1;22807 -1;22913 -1;22952 -1;23278 -1;23326 -1;23499 -1;23524 -1;23625 -1;23646 -1;23663 -1;23686 -1;23724 -1;23772 -1;23665 -1;23688 -1;23726 -1;23774 -1;23801 -1;23835 -1;23869 -1;23911 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04550 R000.0223;21641 R000.0224;21706 R000.0174;22106 R000.0202;22143 R000.0175;22176 R000.0217;22221 R000.0176;22750 R000.0203;22805 R000.0177;22179 R000.0225;22224 R000.0178;22752 R000.0204;22807 R000.0179;22913 R000.0218;22952 R000.0180;23278 R000.0205;23326 R000.0181;23499 R000.0226;23524 R000.0190;23625 R000.0210;23646 R000.0191;23663 R000.0221;23686 R000.0192;23724 R000.0211;23772 R000.0193;23665 R000.0227;23688 R000.0194;23726 R000.0212;23774 R000.0195;23801 R000.0222;23835 R000.0196;23869 R000.0213;23911 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-391825) 67108864, degreeTerms% "04549 1;04550 -1;21641 -1;21706 -1;22106 -1;22143 -1;22176 -1;22221 -1;22750 -1;22805 -1;22179 -1;22224 -1;22752 -1;22807 -1;22913 -1;22952 -1;23278 -1;23326 -1;23499 -1;23524 -1;23625 -1;23646 -1;23663 -1;23686 -1;23724 -1;23772 -1;23665 -1;23688 -1;23726 -1;23774 -1;23801 -1;23835 -1;23869 -1;23911 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-827149) 8388608, degreeTerms% "00070 1;00071 -1;00459 -1;00585 -2;00678 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00071 P001.0443;00459 P001.0483;00585 P001.0482;00585 P001.0479;00678 P001.0602"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 -1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00075 P001.0603;00273 P001.0481;00525 P001.0604;00585 P001.0482;00678 P001.0602"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 -1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1041505) 33554432, degreeTerms% "00448 1;00449 -1;02027 -1;02498 -1;02726 -2;03060 -2;03264 -1;03510 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00449 P001.0481;02027 P001.0537;02498 P003.0965;02726 P001.0533;03060 P001.0528;02726 P001.0581;03060 P001.0570;03264 P001.0534;03510 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-50125) 4194304, degreeTerms% "00448 1;00461 -1;00987 -1;02498 -1;01659 -2;03060 -2;02390 -1;03510 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00461 P001.0481;00987 P001.0566;01659 P001.0524;01659 P001.0525;02390 P001.0526;02498 P003.0965;03060 P001.0528;03060 P001.0570;03510 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-128823) 16777216, degreeTerms% "00448 1;00452 -1;01167 -1;02726 -1;01659 -1;03060 -1;02204 -1;03264 -1;02390 -1;03510 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00452 P001.0571;01167 P001.0531;01659 P001.0524;02204 P001.0532;02390 P001.0526;02726 P001.0533;03060 P001.0528;03264 P001.0534;03510 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-128823) 16777216, degreeTerms% "00448 1;00452 -1;01167 -1;02726 -1;01659 -1;03060 -1;02204 -1;03264 -1;02390 -1;03510 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00452 P001.0571;01167 P001.0531;01659 P001.0524;02204 P001.0532;02390 P001.0526;02726 P001.0533;03060 P001.0528;03264 P001.0534;03510 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2285033) 67108864, degreeTerms% "02023 1;02027 -1;04559 -1;06206 -1;06367 -2;08907 -2;09146 -1;12136 -1;12330 -1;12410 -1;12570 -2;12738 -2;13028 -1;13387 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02027 P002.0921;04559 P002.0922;06206 P002.0923;06367 P002.0924;08907 P002.0925;06367 P002.0926;08907 P002.0927;09146 P002.0928;12136 P002.0929;12330 P002.0955;12410 R000.0231;12570 P003.0963;12738 P002.0933;12570 P003.0964;12738 P002.0935;13028 P002.0936;13387 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1037865) 67108864, degreeTerms% "02023 1;02026 -1;04850 -1;06206 -1;07193 -2;08907 -2;12012 -1;12136 -1;07293 -1;12410 -1;10011 -2;12738 -2;13136 -1;13387 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02026 P002.0921;04850 P002.0938;06206 P002.0923;07193 P002.0939;08907 P002.0925;07193 P002.0940;08907 P002.0927;12012 P002.0941;12136 P002.0929;07293 R000.0232;12410 R000.0231;10011 P002.0943;12738 P002.0933;10011 P002.0944;12738 P002.0935;13136 P002.0945;13387 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-478343) 33554432, degreeTerms% "02023 1;02025 -1;05113 -1;06367 -1;07193 -1;08907 -1;08601 -1;09146 -1;12012 -1;12136 -1;09577 -1;12570 -1;10011 -1;12738 -1;12827 -1;13028 -1;13136 -1;13387 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02025 P002.0946;05113 P002.0947;06367 P002.0924;07193 P002.0939;08907 P002.0925;08601 P002.0948;09146 P002.0928;12012 P002.0941;12136 P002.0929;09577 P003.0960;12570 P003.0963;10011 P002.0943;12738 P002.0933;12827 P002.0950;13028 P002.0936;13136 P002.0945;13387 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-478343) 33554432, degreeTerms% "02023 1;02025 -1;05113 -1;06367 -1;07193 -1;08907 -1;08601 -1;09146 -1;12012 -1;12136 -1;09577 -1;12570 -1;10011 -1;12738 -1;12827 -1;13028 -1;13136 -1;13387 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-146731) 16777216, degreeTerms% "02023 1;02024 -1;06065 -1;12330 -1;07293 -1;12410 -1;09577 -2;12570 -2;10011 -2;12738 -2;12827 -1;13028 -1;13136 -1;13387 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02024 P002.0921;06065 P002.0951;12330 P002.0955;07293 R000.0232;12410 R000.0231;09577 P003.0960;12570 P003.0963;10011 P002.0943;12738 P002.0933;09577 P003.0962;12570 P003.0964;10011 P002.0944;12738 P002.0935;12827 P002.0950;13028 P002.0936;13136 P002.0945;13387 P002.0937"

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
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-10361) 1048576, degreeTerms% "04555 1;04559 -1;16151 -1;16549 -1;16573 -2;17822 -2;17861 -1;21592 -1;21707 -2;22144 -2;22223 -4;22808 -4;22951 -2;23327 -2;23525 -1;23647 -1;23687 -2;23775 -2;23836 -1;23912 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04559 P002.0922;16151 R000.0166;16549 R000.0167;16573 R000.0168;17822 R000.0169;16573 R000.0170;17822 R000.0171;17861 R000.0172;21592 R000.0173;21707 R000.0174;22144 R000.0175;22223 R000.0176;22808 R000.0177;22223 R000.0178;22808 R000.0179;22951 R000.0180;23327 R000.0181;21707 R000.0182;22144 R000.0183;22223 R000.0184;22808 R000.0185;22223 R000.0186;22808 R000.0187;22951 R000.0188;23327 R000.0189;23525 R000.0190;23647 R000.0191;23687 R000.0192;23775 R000.0193;23687 R000.0194;23775 R000.0195;23836 R000.0196;23912 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-793467) 67108864, degreeTerms% "04555 1;04558 -1;16414 -1;16549 -1;17749 -2;17822 -2;21570 -1;21592 -1;22107 -2;22144 -2;22753 -4;22808 -4;23279 -2;23327 -2;23626 -1;23647 -1;23727 -2;23775 -2;23870 -1;23912 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04558 P002.0922;16414 R000.0198;16549 R000.0167;17749 R000.0199;17822 R000.0169;17749 R000.0200;17822 R000.0171;21570 R000.0201;21592 R000.0173;22107 R000.0202;22144 R000.0175;22753 R000.0203;22808 R000.0177;22753 R000.0204;22808 R000.0179;23279 R000.0205;23327 R000.0181;22107 R000.0206;22144 R000.0183;22753 R000.0207;22808 R000.0185;22753 R000.0208;22808 R000.0187;23279 R000.0209;23327 R000.0189;23626 R000.0210;23647 R000.0191;23727 R000.0211;23775 R000.0193;23727 R000.0212;23775 R000.0195;23870 R000.0213;23912 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-294337) 67108864, degreeTerms% "04555 1;04557 -1;16431 -1;16573 -1;17749 -1;17822 -1;17777 -1;17861 -1;21570 -1;21592 -1;22178 -2;22223 -2;22753 -2;22808 -2;22912 -2;22951 -2;23279 -2;23327 -2;23664 -1;23687 -1;23727 -1;23775 -1;23802 -1;23836 -1;23870 -1;23912 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04557 R000.0214;16431 R000.0215;16573 R000.0168;17749 R000.0199;17822 R000.0169;17777 R000.0216;17861 R000.0172;21570 R000.0201;21592 R000.0173;22178 R000.0217;22223 R000.0176;22753 R000.0203;22808 R000.0177;22912 R000.0218;22951 R000.0180;23279 R000.0205;23327 R000.0181;22178 R000.0219;22223 R000.0184;22753 R000.0207;22808 R000.0185;22912 R000.0220;22951 R000.0188;23279 R000.0209;23327 R000.0189;23664 R000.0221;23687 R000.0192;23727 R000.0211;23775 R000.0193;23802 R000.0222;23836 R000.0196;23870 R000.0213;23912 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-294337) 67108864, degreeTerms% "04555 1;04557 -1;16431 -1;16573 -1;17749 -1;17822 -1;17777 -1;17861 -1;21570 -1;21592 -1;22178 -2;22223 -2;22753 -2;22808 -2;22912 -2;22951 -2;23279 -2;23327 -2;23664 -1;23687 -1;23727 -1;23775 -1;23802 -1;23836 -1;23870 -1;23912 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (263829) 33554432, degreeTerms% "04555 1;04556 -1;21642 -1;21707 -1;22107 -1;22144 -1;22178 -2;22223 -2;22753 -2;22808 -2;22912 -1;22951 -1;23279 -1;23327 -1;23500 -1;23525 -1;23626 -1;23647 -1;23664 -2;23687 -2;23727 -2;23775 -2;23802 -1;23836 -1;23870 -1;23912 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04556 R000.0223;21642 R000.0224;21707 R000.0174;22107 R000.0202;22144 R000.0175;22178 R000.0217;22223 R000.0176;22753 R000.0203;22808 R000.0177;22178 R000.0225;22223 R000.0178;22753 R000.0204;22808 R000.0179;22912 R000.0218;22951 R000.0180;23279 R000.0205;23327 R000.0181;23500 R000.0226;23525 R000.0190;23626 R000.0210;23647 R000.0191;23664 R000.0221;23687 R000.0192;23727 R000.0211;23775 R000.0193;23664 R000.0227;23687 R000.0194;23727 R000.0212;23775 R000.0195;23802 R000.0222;23836 R000.0196;23870 R000.0213;23912 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (263829) 33554432, degreeTerms% "04555 1;04556 -1;21642 -1;21707 -1;22107 -1;22144 -1;22178 -2;22223 -2;22753 -2;22808 -2;22912 -1;22951 -1;23279 -1;23327 -1;23500 -1;23525 -1;23626 -1;23647 -1;23664 -2;23687 -2;23727 -2;23775 -2;23802 -1;23836 -1;23870 -1;23912 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-676005) 67108864, degreeTerms% "00582 1;00584 -1;02048 -1;02799 -1;03028 -1;03344 -1;03109 -1;03530 -1;03608 -1;03707 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00584 P001.0478;02048 P002.0780;02799 P002.0817;03028 P002.0770;03344 P002.0771;03109 P002.0781;03530 P002.0813;03608 P002.0774;03707 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-104195) 4194304, degreeTerms% "00582 1;00600 -1;01529 -1;02799 -1;01781 -1;03344 -1;02929 -1;03530 -1;03466 -1;03707 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00600 P001.0478;01529 P002.0776;01781 P002.0769;02799 P002.0817;03344 P002.0771;02929 P002.0820;03466 P002.0773;03530 P002.0813;03707 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-536455) 33554432, degreeTerms% "00582 1;00590 -1;01666 -1;03028 -1;01781 -1;03344 -1;03057 -1;03608 -1;03466 -1;03707 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00590 P001.0478;01666 P002.0768;01781 P002.0769;03028 P002.0770;03344 P002.0771;03057 P002.0772;03466 P002.0773;03608 P002.0774;03707 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-823427) 33554432, degreeTerms% "00582 1;00583 -1;02244 -1;03109 -1;02929 -1;03530 -1;03057 -1;03608 -1;03466 -1;03707 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00583 P001.0478;02244 P002.0814;02929 P002.0820;03057 P002.0772;03466 P002.0773;03109 P002.0781;03530 P002.0813;03608 P002.0774;03707 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-149205) 67108864, degreeTerms% "02043 1;02048 -1;04565 -1;06409 -1;06465 -1;08914 -1;06661 -1;09183 -1;09223 -1;12142 -1;12377 -1;12649 -1;12677 -1;13419 -1;12880 -1;13667 -1;13728 -1;14246 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02048 P003.0966;04565 P003.0967;06409 P003.0968;06465 P003.0969;08914 P003.0970;06661 P003.0971;09183 P003.0972;09223 P003.0973;12142 P003.0974;12377 P003.0975;12649 P003.0976;12677 P003.0977;13419 P003.0978;12880 P003.0979;13667 P003.0980;13728 P003.0981;14246 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1436517) 67108864, degreeTerms% "02043 1;02047 -1;05218 -1;06409 -1;07500 -1;08914 -1;08662 -1;09183 -1;12024 -1;12142 -1;09858 -1;12649 -1;10998 -1;13419 -1;13464 -1;13667 -1;13970 -1;14246 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02047 P003.0966;05218 P003.0983;06409 P003.0968;07500 P003.0984;08914 P003.0970;08662 P003.0985;09183 P003.0972;12024 P003.0986;12142 P003.0974;09858 P003.0987;12649 P003.0976;10998 P003.0988;13419 P003.0978;13464 P003.0989;13667 P003.0980;13970 P003.0990;14246 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1690163) 67108864, degreeTerms% "02043 1;02046 -1;05372 -1;06465 -1;07500 -1;08914 -1;08718 -1;09223 -1;12024 -1;12142 -1;09984 -1;12677 -1;10998 -1;13419 -1;13525 -1;13728 -1;13970 -1;14246 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02046 P003.0966;05372 P003.0991;06465 P003.0969;07500 P003.0984;08914 P003.0970;08718 P003.0992;09223 P003.0973;12024 P003.0986;12142 P003.0974;09984 P003.0993;12677 P003.0977;10998 P003.0988;13419 P003.0978;13525 P003.0994;13728 P003.0981;13970 P003.0990;14246 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1022067) 67108864, degreeTerms% "02043 1;02045 -1;05827 -1;06661 -1;08662 -1;09183 -1;08718 -1;09223 -1;12024 -1;12142 -1;12752 -1;12880 -1;13464 -1;13667 -1;13525 -1;13728 -1;13970 -1;14246 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02045 P003.0966;05827 P003.0995;06661 P003.0971;08662 P003.0985;09183 P003.0972;08718 P003.0992;09223 P003.0973;12024 P003.0986;12142 P003.0974;12752 P003.0996;12880 P003.0979;13464 P003.0989;13667 P003.0980;13525 P003.0994;13728 P003.0981;13970 P003.0990;14246 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-503279) 33554432, degreeTerms% "02043 1;02044 -1;08619 -1;12377 -1;09858 -1;12649 -1;09984 -1;12677 -1;10998 -1;13419 -1;12752 -1;12880 -1;13464 -1;13667 -1;13525 -1;13728 -1;13970 -1;14246 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02044 P003.0966;08619 P003.0997;12377 P003.0975;09858 P003.0987;12649 P003.0976;09984 P003.0993;12677 P003.0977;10998 P003.0988;13419 P003.0978;12752 P003.0996;12880 P003.0979;13464 P003.0989;13667 P003.0980;13525 P003.0994;13728 P003.0981;13970 P003.0990;14246 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-542853) 33554432, degreeTerms% "04560 1;04565 -1;16152 -1;16579 -1;16587 -1;17823 -1;16616 -1;17867 -1;17873 -1;21593 -1;21715 -2;22281 -2;22290 -2;22851 -2;22365 -2;23021 -2;23031 -2;23379 -2;23553 -1;23737 -1;23745 -1;23937 -1;23810 -1;23989 -1;23998 -1;24084 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04565 P003.0967;16152 R000.0237;16579 R000.0238;16587 R000.0239;17823 R000.0240;16616 R000.0241;17867 R000.0242;17873 R000.0243;21593 R000.0244;21715 R000.0245;22281 R000.0246;22290 R000.0247;22851 R000.0248;22365 R000.0249;23021 R000.0250;23031 R000.0251;23379 R000.0252;21715 R000.0253;22281 R000.0254;22290 R000.0255;22851 R000.0256;22365 R000.0257;23021 R000.0258;23031 R000.0259;23379 R000.0260;23553 R000.0261;23737 R000.0262;23745 R000.0263;23937 R000.0264;23810 R000.0265;23989 R000.0266;23998 R000.0267;24084 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1165985) 67108864, degreeTerms% "04560 1;04564 -1;16437 -1;16579 -1;17751 -1;17823 -1;17786 -1;17867 -1;21572 -1;21593 -1;22226 -2;22281 -2;22809 -2;22851 -2;22955 -2;23021 -2;23328 -2;23379 -2;23689 -1;23737 -1;23913 -1;23937 -1;23956 -1;23989 -1;24039 -1;24084 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04564 P003.0967;16437 R000.0269;16579 R000.0238;17751 R000.0270;17823 R000.0240;17786 R000.0271;17867 R000.0242;21572 R000.0272;21593 R000.0244;22226 R000.0273;22281 R000.0246;22809 R000.0274;22851 R000.0248;22955 R000.0275;23021 R000.0250;23328 R000.0276;23379 R000.0252;22226 R000.0277;22281 R000.0254;22809 R000.0278;22851 R000.0256;22955 R000.0279;23021 R000.0258;23328 R000.0280;23379 R000.0260;23689 R000.0281;23737 R000.0262;23913 R000.0282;23937 R000.0264;23956 R000.0283;23989 R000.0266;24039 R000.0284;24084 R000.0268"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (184707) 16777216, degreeTerms% "04560 1;04563 -1;16444 -1;16587 -1;17751 -1;17823 -1;17794 -1;17873 -1;21572 -1;21593 -1;22235 -2;22290 -2;22809 -2;22851 -2;22965 -2;23031 -2;23328 -2;23379 -2;23697 -1;23745 -1;23913 -1;23937 -1;23965 -1;23998 -1;24039 -1;24084 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04563 P003.0967;16444 R000.0285;16587 R000.0239;17751 R000.0270;17823 R000.0240;17794 R000.0286;17873 R000.0243;21572 R000.0272;21593 R000.0244;22235 R000.0287;22290 R000.0247;22809 R000.0274;22851 R000.0248;22965 R000.0288;23031 R000.0251;23328 R000.0276;23379 R000.0252;22235 R000.0289;22290 R000.0255;22809 R000.0278;22851 R000.0256;22965 R000.0290;23031 R000.0259;23328 R000.0280;23379 R000.0260;23697 R000.0291;23745 R000.0263;23913 R000.0282;23937 R000.0264;23965 R000.0292;23998 R000.0267;24039 R000.0284;24084 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-149747) 8388608, degreeTerms% "04560 1;04562 -1;16466 -1;16616 -1;17786 -1;17867 -1;17794 -1;17873 -1;21572 -1;21593 -1;22326 -2;22365 -2;22955 -2;23021 -2;22965 -2;23031 -2;23328 -2;23379 -2;23776 -1;23810 -1;23956 -1;23989 -1;23965 -1;23998 -1;24039 -1;24084 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04562 P003.0967;16466 R000.0293;16616 R000.0241;17786 R000.0271;17867 R000.0242;17794 R000.0286;17873 R000.0243;21572 R000.0272;21593 R000.0244;22326 R000.0294;22365 R000.0249;22955 R000.0275;23021 R000.0250;22965 R000.0288;23031 R000.0251;23328 R000.0276;23379 R000.0252;22326 R000.0295;22365 R000.0257;22955 R000.0279;23021 R000.0258;22965 R000.0290;23031 R000.0259;23328 R000.0280;23379 R000.0260;23776 R000.0296;23810 R000.0265;23956 R000.0283;23989 R000.0266;23965 R000.0292;23998 R000.0267;24039 R000.0284;24084 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2205) 4194304, degreeTerms% "04560 1;04561 -1;21649 -1;21715 -1;22226 -1;22281 -1;22235 -1;22290 -1;22809 -1;22851 -1;22326 -1;22365 -1;22955 -1;23021 -1;22965 -1;23031 -1;23328 -1;23379 -1;23526 -1;23553 -1;23689 -1;23737 -1;23697 -1;23745 -1;23913 -1;23937 -1;23776 -1;23810 -1;23956 -1;23989 -1;23965 -1;23998 -1;24039 -1;24084 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04561 R000.0297;21649 R000.0298;21715 R000.0245;22226 R000.0273;22281 R000.0246;22235 R000.0287;22290 R000.0247;22809 R000.0274;22851 R000.0248;22326 R000.0294;22365 R000.0249;22955 R000.0275;23021 R000.0250;22965 R000.0288;23031 R000.0251;23328 R000.0276;23379 R000.0252;23526 R000.0299;23553 R000.0261;23689 R000.0281;23737 R000.0262;23697 R000.0291;23745 R000.0263;23913 R000.0282;23937 R000.0264;23776 R000.0296;23810 R000.0265;23956 R000.0283;23989 R000.0266;23965 R000.0292;23998 R000.0267;24039 R000.0284;24084 R000.0268"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (2205) 4194304, degreeTerms% "04560 1;04561 -1;21649 -1;21715 -1;22226 -1;22281 -1;22235 -1;22290 -1;22809 -1;22851 -1;22326 -1;22365 -1;22955 -1;23021 -1;22965 -1;23031 -1;23328 -1;23379 -1;23526 -1;23553 -1;23689 -1;23737 -1;23697 -1;23745 -1;23913 -1;23937 -1;23776 -1;23810 -1;23956 -1;23989 -1;23965 -1;23998 -1;24039 -1;24084 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00641 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3723559) 67108864, degreeTerms% "00641 1;00643 -1;02064 -1;02875 -2;03402 -1;03125 -1;03575 -2;03735 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00643 P001.0478;02064 P002.0780;02875 P002.0817;02875 P002.0821;03402 P002.0771;03125 P002.0781;03575 P002.0813;03575 P002.0822;03735 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00641 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-249281) 4194304, degreeTerms% "00641 1;00649 -1;01587 -1;02875 -1;01813 -1;03402 -1;03005 -1;03575 -1;03482 -1;03735 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00649 P003.0998;01587 P002.0776;01813 P002.0769;02875 P002.0817;03402 P002.0771;03005 P002.0820;03482 P002.0773;03575 P002.0813;03735 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-249281) 4194304, degreeTerms% "00641 1;00649 -1;01587 -1;02875 -1;01813 -1;03402 -1;03005 -1;03575 -1;03482 -1;03735 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00641 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6339641) 67108864, degreeTerms% "00641 1;00642 -1;02265 -1;03125 -1;03005 -2;03575 -2;03482 -1;03735 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00642 P001.0478;02265 P002.0814;03005 P002.0820;03005 P002.0829;03482 P002.0773;03125 P002.0781;03575 P002.0813;03575 P002.0822;03735 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-523685) 33554432, degreeTerms% "02060 1;02064 -1;04570 -1;06416 -2;08920 -1;06667 -1;09190 -2;12148 -1;12382 -1;12656 -2;13425 -1;12886 -1;13674 -2;14252 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02064 P003.0966;04570 P003.0967;06416 P003.0968;06416 P003.0969;08920 P003.0970;06667 P003.0971;09190 P003.0972;09190 P003.0973;12148 P003.0974;12382 P003.0975;12656 P003.0999;12656 P003.0977;13425 P003.1000;12886 P003.0979;13674 P003.0980;13674 P003.0981;14252 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1022613) 33554432, degreeTerms% "02060 1;02063 -1;05246 -1;06416 -1;07513 -1;08920 -1;08669 -1;09190 -1;12029 -1;12148 -1;09879 -1;12656 -1;11018 -1;13425 -1;13471 -1;13674 -1;13976 -1;14252 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02063 P003.1001;05246 P003.0983;06416 P003.0968;07513 P003.0984;08920 P003.0970;08669 P003.0985;09190 P003.0972;12029 P003.0986;12148 P003.0974;09879 P003.0987;12656 P003.0999;11018 P003.0988;13425 P003.1000;13471 P003.0989;13674 P003.0980;13976 P003.0990;14252 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1022613) 33554432, degreeTerms% "02060 1;02063 -1;05246 -1;06416 -1;07513 -1;08920 -1;08669 -1;09190 -1;12029 -1;12148 -1;09879 -1;12656 -1;11018 -1;13425 -1;13471 -1;13674 -1;13976 -1;14252 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2468759) 67108864, degreeTerms% "02060 1;02062 -1;05833 -1;06667 -1;08669 -2;09190 -2;12029 -1;12148 -1;12758 -1;12886 -1;13471 -2;13674 -2;13976 -1;14252 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02062 P003.0966;05833 P003.0995;06667 P003.0971;08669 P003.0985;09190 P003.0972;08669 P003.0992;09190 P003.0973;12029 P003.0986;12148 P003.0974;12758 P003.0996;12886 P003.0979;13471 P003.0989;13674 P003.0980;13471 P003.0994;13674 P003.0981;13976 P003.0990;14252 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3286253) 67108864, degreeTerms% "02060 1;02061 -1;08633 -1;12382 -1;09879 -2;12656 -2;11018 -1;13425 -1;12758 -1;12886 -1;13471 -2;13674 -2;13976 -1;14252 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02061 P003.0966;08633 P003.0997;12382 P003.0975;09879 P003.0987;12656 P003.0999;09879 P003.0993;12656 P003.0977;11018 P003.0988;13425 P003.1000;12758 P003.0996;12886 P003.0979;13471 P003.0989;13674 P003.0980;13471 P003.0994;13674 P003.0981;13976 P003.0990;14252 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2234495) 67108864, degreeTerms% "04566 1;04570 -1;16153 -1;16580 -2;17824 -1;16617 -1;17868 -2;21594 -1;21716 -2;22282 -4;22852 -2;22366 -2;23022 -4;23380 -2;23554 -1;23738 -2;23938 -1;23811 -1;23990 -2;24085 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04570 P003.0967;16153 R000.0237;16580 R000.0238;16580 R000.0239;17824 R000.0240;16617 R000.0241;17868 R000.0242;17868 R000.0243;21594 R000.0244;21716 R000.0245;22282 R000.0246;22282 R000.0247;22852 R000.0248;22366 R000.0249;23022 R000.0250;23022 R000.0251;23380 R000.0252;21716 R000.0253;22282 R000.0254;22282 R000.0255;22852 R000.0256;22366 R000.0257;23022 R000.0258;23022 R000.0259;23380 R000.0260;23554 R000.0261;23738 R000.0262;23738 R000.0263;23938 R000.0264;23811 R000.0265;23990 R000.0266;23990 R000.0267;24085 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (36419) 67108864, degreeTerms% "04566 1;04569 -1;16438 -1;16580 -1;17752 -1;17824 -1;17787 -1;17868 -1;21573 -1;21594 -1;22227 -2;22282 -2;22810 -2;22852 -2;22956 -2;23022 -2;23329 -2;23380 -2;23690 -1;23738 -1;23914 -1;23938 -1;23957 -1;23990 -1;24040 -1;24085 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04569 R000.0300;16438 R000.0269;16580 R000.0238;17752 R000.0270;17824 R000.0240;17787 R000.0271;17868 R000.0242;21573 R000.0272;21594 R000.0244;22227 R000.0273;22282 R000.0246;22810 R000.0274;22852 R000.0248;22956 R000.0275;23022 R000.0250;23329 R000.0276;23380 R000.0252;22227 R000.0277;22282 R000.0254;22810 R000.0278;22852 R000.0256;22956 R000.0279;23022 R000.0258;23329 R000.0280;23380 R000.0260;23690 R000.0281;23738 R000.0262;23914 R000.0282;23938 R000.0264;23957 R000.0283;23990 R000.0266;24040 R000.0284;24085 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (36419) 67108864, degreeTerms% "04566 1;04569 -1;16438 -1;16580 -1;17752 -1;17824 -1;17787 -1;17868 -1;21573 -1;21594 -1;22227 -2;22282 -2;22810 -2;22852 -2;22956 -2;23022 -2;23329 -2;23380 -2;23690 -1;23738 -1;23914 -1;23938 -1;23957 -1;23990 -1;24040 -1;24085 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-131451) 4194304, degreeTerms% "04566 1;04568 -1;16467 -1;16617 -1;17787 -2;17868 -2;21573 -1;21594 -1;22327 -2;22366 -2;22956 -4;23022 -4;23329 -2;23380 -2;23777 -1;23811 -1;23957 -2;23990 -2;24040 -1;24085 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04568 P003.0967;16467 R000.0293;16617 R000.0241;17787 R000.0271;17868 R000.0242;17787 R000.0286;17868 R000.0243;21573 R000.0272;21594 R000.0244;22327 R000.0294;22366 R000.0249;22956 R000.0275;23022 R000.0250;22956 R000.0288;23022 R000.0251;23329 R000.0276;23380 R000.0252;22327 R000.0295;22366 R000.0257;22956 R000.0279;23022 R000.0258;22956 R000.0290;23022 R000.0259;23329 R000.0280;23380 R000.0260;23777 R000.0296;23811 R000.0265;23957 R000.0283;23990 R000.0266;23957 R000.0292;23990 R000.0267;24040 R000.0284;24085 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1592479) 67108864, degreeTerms% "04566 1;04567 -1;21650 -1;21716 -1;22227 -2;22282 -2;22810 -1;22852 -1;22327 -1;22366 -1;22956 -2;23022 -2;23329 -1;23380 -1;23527 -1;23554 -1;23690 -2;23738 -2;23914 -1;23938 -1;23777 -1;23811 -1;23957 -2;23990 -2;24040 -1;24085 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04567 R000.0297;21650 R000.0298;21716 R000.0245;22227 R000.0273;22282 R000.0246;22227 R000.0287;22282 R000.0247;22810 R000.0274;22852 R000.0248;22327 R000.0294;22366 R000.0249;22956 R000.0275;23022 R000.0250;22956 R000.0288;23022 R000.0251;23329 R000.0276;23380 R000.0252;23527 R000.0299;23554 R000.0261;23690 R000.0281;23738 R000.0262;23690 R000.0291;23738 R000.0263;23914 R000.0282;23938 R000.0264;23777 R000.0296;23811 R000.0265;23957 R000.0283;23990 R000.0266;23957 R000.0292;23990 R000.0267;24040 R000.0284;24085 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (1592479) 67108864, degreeTerms% "04566 1;04567 -1;21650 -1;21716 -1;22227 -2;22282 -2;22810 -1;22852 -1;22327 -1;22366 -1;22956 -2;23022 -2;23329 -1;23380 -1;23527 -1;23554 -1;23690 -2;23738 -2;23914 -1;23938 -1;23777 -1;23811 -1;23957 -2;23990 -2;24040 -1;24085 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (984613) 67108864, degreeTerms% "02080 1;02085 -1;04577 -1;06430 -1;06479 -1;08934 -1;06681 -1;09196 -1;09236 -1;12154 -1;12347 -1;12663 -1;12684 -1;13432 -1;12893 -1;13681 -1;13735 -1;14259 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02085 P003.0966;04577 P003.0967;06430 P003.0968;06479 P003.0969;08934 P003.0970;06681 P003.0971;09196 P003.0972;09236 P003.0973;12154 P003.0974;12347 P003.0975;12663 P003.0999;12684 P003.0977;13432 P003.1000;12893 P003.0979;13681 P003.0980;13735 P003.0981;14259 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-20553) 2097152, degreeTerms% "02080 1;02084 -1;05253 -1;06430 -1;07525 -1;08934 -1;08676 -1;09196 -1;12035 -1;12154 -1;09893 -1;12663 -1;11036 -1;13432 -1;13478 -1;13681 -1;13983 -1;14259 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02084 P003.0966;05253 P003.0983;06430 P003.0968;07525 P003.0984;08934 P003.0970;08676 P003.0985;09196 P003.0972;12035 P003.0986;12154 P003.0974;09893 P003.0987;12663 P003.0999;11036 P003.0988;13432 P003.1000;13478 P003.0989;13681 P003.0980;13983 P003.0990;14259 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1925595) 67108864, degreeTerms% "02080 1;02083 -1;05379 -1;06479 -1;07525 -1;08934 -1;08725 -1;09236 -1;12035 -1;12154 -1;09998 -1;12684 -1;11036 -1;13432 -1;13532 -1;13735 -1;13983 -1;14259 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02083 P003.0966;05379 P003.0991;06479 P003.0969;07525 P003.0984;08934 P003.0970;08725 P003.0992;09236 P003.0973;12035 P003.0986;12154 P003.0974;09998 P003.0993;12684 P003.0977;11036 P003.0988;13432 P003.1000;13532 P003.0994;13735 P003.0981;13983 P003.0990;14259 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2103271) 33554432, degreeTerms% "02080 1;02082 -1;05840 -1;06681 -1;08676 -1;09196 -1;08725 -1;09236 -1;12035 -1;12154 -1;12765 -1;12893 -1;13478 -1;13681 -1;13532 -1;13735 -1;13983 -1;14259 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02082 P003.0966;05840 P003.0995;06681 P003.0971;08676 P003.0985;09196 P003.0972;08725 P003.0992;09236 P003.0973;12035 P003.0986;12154 P003.0974;12765 P003.0996;12893 P003.0979;13478 P003.0989;13681 P003.0980;13532 P003.0994;13735 P003.0981;13983 P003.0990;14259 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-343281) 33554432, degreeTerms% "02080 1;02081 -1;08559 -1;12347 -1;09893 -1;12663 -1;09998 -1;12684 -1;11036 -1;13432 -1;12765 -1;12893 -1;13478 -1;13681 -1;13532 -1;13735 -1;13983 -1;14259 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02081 P003.0966;08559 P003.0997;12347 P003.0975;09893 P003.0987;12663 P003.0999;09998 P003.0993;12684 P003.0977;11036 P003.0988;13432 P003.1000;12765 P003.0996;12893 P003.0979;13478 P003.0989;13681 P003.0980;13532 P003.0994;13735 P003.0981;13983 P003.0990;14259 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2113041) 67108864, degreeTerms% "04571 1;04577 -1;16154 -1;16582 -1;16589 -1;17826 -1;16619 -1;17869 -1;17875 -1;21595 -1;21709 -1;22283 -1;22291 -1;22853 -1;22367 -1;23023 -1;23032 -1;23381 -1;21717 -1;22284 -1;22292 -1;22854 -1;22368 -1;23024 -1;23033 -1;23382 -1;23555 -1;23739 -1;23746 -1;23939 -1;23812 -1;23991 -1;23999 -1;24086 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04577 P003.0967;16154 R000.0237;16582 R000.0238;16589 R000.0239;17826 R000.0240;16619 R000.0241;17869 R000.0242;17875 R000.0243;21595 R000.0244;21709 R000.0245;22283 R000.0246;22291 R000.0247;22853 R000.0248;22367 R000.0249;23023 R000.0250;23032 R000.0251;23381 R000.0252;21717 R000.0253;22284 R000.0254;22292 R000.0255;22854 R000.0256;22368 R000.0257;23024 R000.0258;23033 R000.0259;23382 R000.0260;23555 R000.0261;23739 R000.0262;23746 R000.0263;23939 R000.0264;23812 R000.0265;23991 R000.0266;23999 R000.0267;24086 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03504
end

module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P026

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-184209) 8388608, degreeTerms% "03520 1;03521 -1;09318 -1;11340 -1;13661 -1;14880 -1;13802 -1;14955 -1;15126 -1;15509 -1;11595 -1;11859 -1;15240 -1;15565 -1;15250 -1;15609 -1;15798 -1;15832 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03521 P000.0231;09318 P000.0232;11340 P000.0207;13661 P000.0221;14880 P000.0208;13802 P000.0228;14955 P000.0209;15126 P000.0222;15509 P000.0210;11595 P000.0233;11859 P000.0215;15240 P000.0225;15565 P000.0216;15250 P000.0230;15609 P000.0217;15798 P000.0226;15832 P000.0218"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-142703) 16777216, degreeTerms% "03536 1;03544 -1;08484 -1;11262 -2;11837 -1;11347 -2;14892 -4;15515 -2;11864 -1;15576 -2;15838 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03544 P000.0202;08484 P000.0203;11262 P000.0204;11262 P000.0205;11837 P000.0206;11347 P000.0207;14892 P000.0208;14892 P000.0209;15515 P000.0210;11347 P000.0211;14892 P000.0212;14892 P000.0213;15515 P000.0214;11864 P000.0215;15576 P000.0216;15576 P000.0217;15838 P000.0218"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (263235) 33554432, degreeTerms% "03536 1;03540 -1;09197 -1;11262 -1;11500 -1;11837 -1;13701 -2;14892 -2;15152 -2;15515 -2;15244 -1;15576 -1;15802 -1;15838 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03540 P000.0234;09197 P000.0219;11262 P000.0204;11500 P000.0220;11837 P000.0206;13701 P000.0221;14892 P000.0208;15152 P000.0222;15515 P000.0210;13701 P000.0223;14892 P000.0212;15152 P000.0224;15515 P000.0214;15244 P000.0225;15576 P000.0216;15802 P000.0235;15838 P000.0218"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (263235) 33554432, degreeTerms% "03536 1;03540 -1;09197 -1;11262 -1;11500 -1;11837 -1;13701 -2;14892 -2;15152 -2;15515 -2;15244 -1;15576 -1;15802 -1;15838 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03540 P000.0234;09197 P000.0219;11262 P000.0204;11500 P000.0220;11837 P000.0206;13701 P000.0221;14892 P000.0208;15152 P000.0222;15515 P000.0210;13701 P000.0223;14892 P000.0212;15152 P000.0224;15515 P000.0214;15244 P000.0225;15576 P000.0216;15802 P000.0235;15838 P000.0218"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-20247) 2097152, degreeTerms% "03536 1;03537 -1;09325 -1;11347 -1;13701 -2;14892 -2;15152 -1;15515 -1;11601 -1;11864 -1;15244 -2;15576 -2;15802 -1;15838 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03537 P000.0231;09325 P000.0232;11347 P000.0207;13701 P000.0221;14892 P000.0208;13701 P000.0228;14892 P000.0209;15152 P000.0222;15515 P000.0210;11601 P000.0233;11864 P000.0215;15244 P000.0225;15576 P000.0216;15244 P000.0230;15576 P000.0217;15802 P000.0235;15838 P000.0218"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03536 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-20247) 2097152, degreeTerms% "03536 1;03537 -1;09325 -1;11347 -1;13701 -2;14892 -2;15152 -1;15515 -1;11601 -1;11864 -1;15244 -2;15576 -2;15802 -1;15838 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03537 P000.0231;09325 P000.0232;11347 P000.0207;13701 P000.0221;14892 P000.0208;13701 P000.0228;14892 P000.0209;15152 P000.0222;15515 P000.0210;11601 P000.0233;11864 P000.0215;15244 P000.0225;15576 P000.0216;15244 P000.0230;15576 P000.0217;15802 P000.0235;15838 P000.0218"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1949625) 67108864, degreeTerms% "03548 1;03557 -1;08489 -1;11268 -2;11307 -2;11841 -2;14887 -1;14899 -2;15520 -2;14962 -1;15527 -2;15843 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03557 P000.0202;08489 P000.0203;11268 P000.0204;11307 P000.0205;11841 P000.0206;11268 P000.0207;14887 P000.0208;14899 P000.0236;15520 P000.0210;11307 P000.0211;14899 P000.0212;14962 P000.0213;15527 P000.0214;11841 P000.0215;15520 P000.0216;15527 P000.0217;15843 P000.0218"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-155161) 67108864, degreeTerms% "03548 1;03551 -1;09203 -1;11268 -1;11518 -1;11841 -1;13682 -1;14887 -1;15176 -2;15520 -2;13708 -1;14899 -1;15183 -1;15527 -1;15807 -1;15843 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03551 P000.0237;09203 P000.0219;11268 P000.0204;11518 P000.0220;11841 P000.0206;13682 P000.0221;14887 P000.0208;15176 P000.0222;15520 P000.0210;13708 P000.0223;14899 P000.0212;15183 P000.0224;15527 P000.0214;15176 P000.0225;15520 P000.0216;15807 P000.0235;15843 P000.0218"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-541789) 33554432, degreeTerms% "03548 1;03549 -1;09304 -1;11307 -1;11518 -1;11841 -1;13708 -1;14899 -1;15176 -1;15520 -1;13809 -1;14962 -1;15183 -2;15527 -2;15807 -1;15843 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03549 P000.0237;09304 P000.0227;11307 P000.0205;11518 P000.0220;11841 P000.0206;13708 P000.0238;14899 P000.0236;15176 P000.0222;15520 P000.0210;13809 P000.0229;14962 P000.0213;15183 P000.0224;15527 P000.0214;15183 P000.0230;15527 P000.0217;15807 P000.0235;15843 P000.0218"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-155161) 67108864, degreeTerms% "03548 1;03551 -1;09203 -1;11268 -1;13682 -1;14887 -1;13708 -1;14899 -1;15176 -2;15520 -2;11518 -1;11841 -1;15183 -1;15527 -1;15807 -1;15843 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03551 P000.0237;09203 P000.0219;11268 P000.0204;11518 P000.0220;11841 P000.0206;13682 P000.0221;14887 P000.0208;15176 P000.0222;15520 P000.0210;13708 P000.0223;14899 P000.0212;15183 P000.0224;15527 P000.0214;15176 P000.0225;15520 P000.0216;15807 P000.0235;15843 P000.0218"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03548 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-541789) 33554432, degreeTerms% "03548 1;03549 -1;09304 -1;11307 -1;13708 -1;14899 -1;13809 -1;14962 -1;15183 -2;15527 -2;11518 -1;11841 -1;15176 -1;15520 -1;15807 -1;15843 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03549 P000.0237;09304 P000.0227;11307 P000.0205;11518 P000.0220;11841 P000.0206;13708 P000.0238;14899 P000.0236;15176 P000.0222;15520 P000.0210;13809 P000.0229;14962 P000.0213;15183 P000.0224;15527 P000.0214;15183 P000.0230;15527 P000.0217;15807 P000.0235;15843 P000.0218"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-324285) 33554432, degreeTerms% "03561 1;03576 -1;08500 -1;11281 -1;11333 -1;11847 -1;11360 -1;14913 -1;14995 -1;15533 -1;11381 -1;14920 -1;15009 -1;15540 -1;11869 -1;15582 -1;15621 -1;15861 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03576 P000.0202;08500 P000.0203;11281 P000.0204;11333 P000.0205;11847 P000.0206;11360 P000.0207;14913 P000.0208;14995 P000.0209;15533 P000.0210;11381 P000.0211;14920 P000.0212;15009 P000.0213;15540 P000.0214;11869 P000.0215;15582 P000.0216;15621 P000.0217;15861 P000.0218"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2309119) 67108864, degreeTerms% "03561 1;03571 -1;09184 -1;11281 -1;11487 -1;11847 -1;13628 -1;14913 -1;15133 -1;15533 -1;13668 -1;14920 -1;15145 -1;15540 -1;15176 -1;15582 -1;15807 -1;15861 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03571 P000.0202;09184 P000.0219;11281 P000.0204;11487 P000.0220;11847 P000.0206;13628 P000.0221;14913 P000.0208;15133 P000.0222;15533 P000.0210;13668 P000.0223;14920 P000.0212;15145 P000.0224;15540 P000.0214;15176 P000.0239;15582 P000.0216;15807 P000.0240;15861 P000.0218"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-403435) 33554432, degreeTerms% "03561 1;03567 -1;09311 -1;11333 -1;11487 -1;11847 -1;13755 -1;14995 -1;15133 -1;15533 -1;13814 -1;15009 -1;15145 -1;15540 -1;15233 -1;15621 -1;15807 -1;15861 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03567 P000.0202;09311 P000.0227;11333 P000.0205;11487 P000.0220;11847 P000.0206;13755 P000.0238;14995 P000.0209;15133 P000.0222;15533 P000.0210;13814 P000.0229;15009 P000.0213;15145 P000.0224;15540 P000.0214;15233 P000.0241;15621 P000.0217;15807 P000.0240;15861 P000.0218"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-607111) 33554432, degreeTerms% "03561 1;03564 -1;09244 -1;11360 -1;13628 -1;14913 -1;13755 -1;14995 -1;15133 -1;15533 -1;11563 -1;11869 -1;15176 -1;15582 -1;15233 -1;15621 -1;15807 -1;15861 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03564 P000.0202;09244 P000.0232;11360 P000.0207;13628 P000.0221;14913 P000.0208;13755 P000.0238;14995 P000.0209;15133 P000.0222;15533 P000.0210;11563 P000.0233;11869 P000.0215;15176 P000.0239;15582 P000.0216;15233 P000.0241;15621 P000.0217;15807 P000.0240;15861 P000.0218"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03561 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-57897) 1048576, degreeTerms% "03561 1;03562 -1;09331 -1;11381 -1;13668 -1;14920 -1;13814 -1;15009 -1;15145 -1;15540 -1;11563 -1;11869 -1;15176 -1;15582 -1;15233 -1;15621 -1;15807 -1;15861 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03562 P000.0202;09331 P000.0242;11381 P000.0211;13668 P000.0223;14920 P000.0212;13814 P000.0229;15009 P000.0213;15145 P000.0224;15540 P000.0214;11563 P000.0233;11869 P000.0215;15176 P000.0239;15582 P000.0216;15233 P000.0241;15621 P000.0217;15807 P000.0240;15861 P000.0218"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3846131) 67108864, degreeTerms% "03582 1;03597 -1;08507 -1;11294 -1;11320 -1;11853 -1;11367 -1;14934 -1;14974 -1;15546 -1;11388 -1;14948 -1;14981 -1;15553 -1;11875 -1;15596 -1;15614 -1;15868 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03597 P000.0202;08507 P000.0203;11294 P000.0204;11320 P000.0205;11853 P000.0206;11367 P000.0207;14934 P000.0208;14974 P000.0209;15546 P000.0210;11388 P000.0211;14948 P000.0212;14981 P000.0213;15553 P000.0214;11875 P000.0215;15596 P000.0216;15614 P000.0217;15868 P000.0218"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1326945) 33554432, degreeTerms% "03582 1;03592 -1;09210 -1;11294 -1;11505 -1;11853 -1;13687 -1;14934 -1;15158 -1;15546 -1;13715 -1;14948 -1;15169 -1;15553 -1;15219 -1;15596 -1;15815 -1;15868 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03592 P000.0202;09210 P000.0219;11294 P000.0204;11505 P000.0220;11853 P000.0206;13687 P000.0221;14934 P000.0208;15158 P000.0222;15546 P000.0210;13715 P000.0223;14948 P000.0212;15169 P000.0224;15553 P000.0214;15219 P000.0239;15596 P000.0216;15815 P000.0226;15868 P000.0218"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4112211) 33554432, degreeTerms% "03582 1;03588 -1;09237 -1;11320 -1;11505 -1;11853 -1;13649 -1;14974 -1;15158 -1;15546 -1;13748 -1;14981 -1;15169 -1;15553 -1;15190 -1;15614 -1;15815 -1;15868 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03588 P000.0202;09237 P000.0227;11320 P000.0205;11505 P000.0220;11853 P000.0206;13649 P000.0228;14974 P000.0209;15158 P000.0222;15546 P000.0210;13748 P000.0229;14981 P000.0213;15169 P000.0224;15553 P000.0214;15190 P000.0241;15614 P000.0217;15815 P000.0226;15868 P000.0218"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5061815) 67108864, degreeTerms% "03582 1;03585 -1;09251 -1;11367 -1;13687 -1;14934 -1;13649 -1;14974 -1;15158 -1;15546 -1;11570 -1;11875 -1;15219 -1;15596 -1;15190 -1;15614 -1;15815 -1;15868 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03585 P000.0202;09251 P000.0243;11367 P000.0207;13687 P000.0221;14934 P000.0208;13649 P000.0228;14974 P000.0209;15158 P000.0222;15546 P000.0210;11570 P000.0244;11875 P000.0215;15219 P000.0239;15596 P000.0216;15190 P000.0241;15614 P000.0217;15815 P000.0226;15868 P000.0218"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03582 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5510617) 33554432, degreeTerms% "03582 1;03583 -1;09338 -1;11388 -1;13715 -1;14948 -1;13748 -1;14981 -1;15169 -1;15553 -1;11570 -1;11875 -1;15219 -1;15596 -1;15190 -1;15614 -1;15815 -1;15868 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03583 P000.0202;09338 P000.0242;11388 P000.0211;13715 P000.0223;14948 P000.0212;13748 P000.0229;14981 P000.0213;15169 P000.0224;15553 P000.0214;11570 P000.0244;11875 P000.0215;15219 P000.0239;15596 P000.0216;15190 P000.0241;15614 P000.0217;15815 P000.0226;15868 P000.0218"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2217477) 67108864, degreeTerms% "03603 1;03612 -1;08523 -1;11421 -2;11468 -2;11882 -2;15045 -1;15069 -2;15632 -2;15121 -1;15677 -2;15875 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03612 P000.0202;08523 P000.0203;11421 P000.0204;11468 P000.0205;11882 P000.0206;11421 P000.0207;15045 P000.0208;15069 P000.0236;15632 P000.0210;11468 P000.0211;15069 P000.0212;15121 P000.0213;15677 P000.0214;11882 P000.0215;15632 P000.0216;15677 P000.0217;15875 P000.0218"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-20397) 4194304, degreeTerms% "03603 1;03606 -1;09217 -1;11421 -1;11525 -1;11882 -1;13623 -1;15045 -1;15126 -2;15632 -2;13722 -1;15069 -1;15197 -1;15677 -1;15798 -1;15875 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03606 P000.0237;09217 P000.0219;11421 P000.0204;11525 P000.0220;11882 P000.0206;13623 P000.0221;15045 P000.0208;15126 P000.0245;15632 P000.0210;13722 P000.0223;15069 P000.0212;15197 P000.0246;15677 P000.0214;15126 P000.0239;15632 P000.0216;15798 P000.0240;15875 P000.0218"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-843075) 33554432, degreeTerms% "03603 1;03604 -1;09345 -1;11468 -1;11525 -1;11882 -1;13722 -1;15069 -1;15126 -1;15632 -1;13821 -1;15121 -1;15197 -2;15677 -2;15798 -1;15875 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03604 P000.0237;09345 P000.0227;11468 P000.0205;11525 P000.0220;11882 P000.0206;13722 P000.0238;15069 P000.0236;15126 P000.0245;15632 P000.0210;13821 P000.0229;15121 P000.0213;15197 P000.0246;15677 P000.0214;15197 P000.0241;15677 P000.0217;15798 P000.0240;15875 P000.0218"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-20397) 4194304, degreeTerms% "03603 1;03606 -1;09217 -1;11421 -1;13623 -1;15045 -1;13722 -1;15069 -1;15126 -2;15632 -2;11525 -1;11882 -1;15197 -1;15677 -1;15798 -1;15875 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03606 P000.0237;09217 P000.0219;11421 P000.0204;11525 P000.0220;11882 P000.0206;13623 P000.0221;15045 P000.0208;15126 P000.0245;15632 P000.0210;13722 P000.0223;15069 P000.0212;15197 P000.0246;15677 P000.0214;15126 P000.0239;15632 P000.0216;15798 P000.0240;15875 P000.0218"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03603 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-843075) 33554432, degreeTerms% "03603 1;03604 -1;09345 -1;11468 -1;13722 -1;15069 -1;13821 -1;15121 -1;15197 -2;15677 -2;11525 -1;11882 -1;15126 -1;15632 -1;15798 -1;15875 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03604 P000.0237;09345 P000.0227;11468 P000.0205;11525 P000.0220;11882 P000.0206;13722 P000.0238;15069 P000.0236;15126 P000.0245;15632 P000.0210;13821 P000.0229;15121 P000.0213;15197 P000.0246;15677 P000.0214;15197 P000.0241;15677 P000.0217;15798 P000.0240;15875 P000.0218"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3032857) 33554432, degreeTerms% "03616 1;03627 -1;08528 -1;11428 -1;11475 -1;11888 -1;11441 -2;15050 -2;15095 -2;15645 -2;11894 -1;15652 -1;15683 -1;15879 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03627 P000.0202;08528 P000.0203;11428 P000.0204;11475 P000.0205;11888 P000.0206;11441 P000.0207;15050 P000.0208;15095 P000.0236;15645 P000.0210;11441 P000.0211;15050 P000.0212;15095 P000.0247;15645 P000.0214;11894 P000.0215;15652 P000.0216;15683 P000.0217;15879 P000.0218"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5528995) 67108864, degreeTerms% "03616 1;03623 -1;09224 -1;11428 -1;11532 -1;11888 -1;13635 -2;15050 -2;15138 -2;15645 -2;15152 -1;15652 -1;15802 -1;15879 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03623 P000.0202;09224 P000.0219;11428 P000.0204;11532 P000.0220;11888 P000.0206;13635 P000.0221;15050 P000.0208;15138 P000.0245;15645 P000.0210;13635 P000.0223;15050 P000.0212;15138 P000.0246;15645 P000.0214;15152 P000.0239;15652 P000.0216;15802 P000.0240;15879 P000.0218"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2973143) 33554432, degreeTerms% "03616 1;03620 -1;09352 -1;11475 -1;11532 -1;11888 -1;13762 -2;15095 -2;15138 -2;15645 -2;15209 -1;15683 -1;15802 -1;15879 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03620 P000.0202;09352 P000.0227;11475 P000.0205;11532 P000.0220;11888 P000.0206;13762 P000.0238;15095 P000.0236;15138 P000.0245;15645 P000.0210;13762 P000.0248;15095 P000.0247;15138 P000.0246;15645 P000.0214;15209 P000.0241;15683 P000.0217;15802 P000.0240;15879 P000.0218"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3925097) 67108864, degreeTerms% "03616 1;03617 -1;09258 -1;11441 -1;13635 -1;15050 -1;13762 -1;15095 -1;15138 -1;15645 -1;11545 -1;11894 -1;15152 -1;15652 -1;15209 -1;15683 -1;15802 -1;15879 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03617 P000.0231;09258 P000.0232;11441 P000.0207;13635 P000.0221;15050 P000.0208;13762 P000.0238;15095 P000.0236;15138 P000.0245;15645 P000.0210;11545 P000.0233;11894 P000.0215;15152 P000.0239;15652 P000.0216;15209 P000.0241;15683 P000.0217;15802 P000.0240;15879 P000.0218"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03616 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3925097) 67108864, degreeTerms% "03616 1;03617 -1;09258 -1;11441 -1;13635 -1;15050 -1;13762 -1;15095 -1;15138 -1;15645 -1;11545 -1;11894 -1;15152 -1;15652 -1;15209 -1;15683 -1;15802 -1;15879 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03617 P000.0231;09258 P000.0232;11441 P000.0207;13635 P000.0221;15050 P000.0208;13762 P000.0238;15095 P000.0236;15138 P000.0245;15645 P000.0210;11545 P000.0233;11894 P000.0215;15152 P000.0239;15652 P000.0216;15209 P000.0241;15683 P000.0217;15802 P000.0240;15879 P000.0218"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1447657) 16777216, degreeTerms% "03632 1;03638 -1;08534 -1;11448 -4;11899 -2;15064 -2;15083 -2;15663 -4;15884 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03638 P000.0202;08534 P000.0203;11448 P000.0204;11448 P000.0249;11899 P000.0206;11448 P000.0207;15064 P000.0208;15083 P000.0209;15663 P000.0210;11448 P000.0250;15083 P000.0212;15064 P000.0213;15663 P000.0251;11899 P000.0215;15663 P000.0216;15663 P000.0252;15884 P000.0218"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1287539) 33554432, degreeTerms% "03632 1;03633 -1;09265 -1;11448 -1;11551 -1;11899 -1;13656 -1;15064 -1;15162 -3;15663 -3;13736 -1;15083 -1;15812 -1;15884 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03633 P000.0253;09265 P000.0219;11448 P000.0204;11551 P000.0220;11899 P000.0206;13656 P000.0221;15064 P000.0208;15162 P000.0245;15663 P000.0210;13736 P000.0223;15083 P000.0212;15162 P000.0254;15663 P000.0251;15162 P000.0239;15663 P000.0216;15812 P000.0240;15884 P000.0218"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1287539) 33554432, degreeTerms% "03632 1;03633 -1;09265 -1;11448 -1;11551 -1;11899 -1;13736 -1;15083 -1;15162 -3;15663 -3;13656 -1;15064 -1;15812 -1;15884 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03633 P000.0253;09265 P000.0219;11448 P000.0204;11551 P000.0220;11899 P000.0206;13656 P000.0221;15064 P000.0208;15162 P000.0245;15663 P000.0210;13736 P000.0223;15083 P000.0212;15162 P000.0254;15663 P000.0251;15162 P000.0239;15663 P000.0216;15812 P000.0240;15884 P000.0218"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1287539) 33554432, degreeTerms% "03632 1;03633 -1;09265 -1;11448 -1;13656 -1;15064 -1;13736 -1;15083 -1;15162 -3;15663 -3;11551 -1;11899 -1;15812 -1;15884 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03633 P000.0253;09265 P000.0219;11448 P000.0204;11551 P000.0220;11899 P000.0206;13656 P000.0221;15064 P000.0208;15162 P000.0245;15663 P000.0210;13736 P000.0223;15083 P000.0212;15162 P000.0254;15663 P000.0251;15162 P000.0239;15663 P000.0216;15812 P000.0240;15884 P000.0218"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03632 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1287539) 33554432, degreeTerms% "03632 1;03633 -1;09265 -1;11448 -1;13736 -1;15083 -1;13656 -1;15064 -1;15162 -3;15663 -3;11551 -1;11899 -1;15812 -1;15884 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03633 P000.0253;09265 P000.0219;11448 P000.0204;11551 P000.0220;11899 P000.0206;13656 P000.0221;15064 P000.0208;15162 P000.0245;15663 P000.0210;13736 P000.0223;15083 P000.0212;15162 P000.0254;15663 P000.0251;15162 P000.0239;15663 P000.0216;15812 P000.0240;15884 P000.0218"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1450791) 16777216, degreeTerms% "03641 1;03648 -1;09358 -1;11606 -1;11636 -1;11904 -1;14102 -2;15260 -2;15288 -2;15699 -2;15565 -1;15819 -1;15832 -1;15887 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03648 P000.0255;09358 P000.0256;11606 P000.0257;11636 P000.0258;11904 P000.0259;14102 P000.0260;15260 P000.0261;15288 P000.0262;15699 P000.0263;14102 P000.0264;15260 P000.0265;15288 P000.0266;15699 P000.0267;15565 P000.0268;15819 P000.0269;15832 P000.0270;15887 P000.0271"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1450791) 16777216, degreeTerms% "03641 1;03648 -1;09358 -1;11606 -1;11636 -1;11904 -1;14102 -2;15260 -2;15288 -2;15699 -2;15565 -1;15819 -1;15832 -1;15887 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03648 P000.0255;09358 P000.0256;11606 P000.0257;11636 P000.0258;11904 P000.0259;14102 P000.0260;15260 P000.0261;15288 P000.0262;15699 P000.0263;14102 P000.0264;15260 P000.0265;15288 P000.0266;15699 P000.0267;15565 P000.0268;15819 P000.0269;15832 P000.0270;15887 P000.0271"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2639241) 33554432, degreeTerms% "03641 1;03645 -1;09456 -1;11636 -2;11904 -1;14301 -2;15288 -4;15699 -2;15694 -1;15832 -2;15887 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03645 P000.0272;09456 P000.0273;11636 P000.0258;11636 P000.0274;11904 P000.0259;14301 P000.0275;15288 P000.0262;15288 P000.0276;15699 P000.0263;14301 P000.0277;15288 P000.0266;15288 P000.0278;15699 P000.0267;15694 P000.0279;15832 P000.0270;15832 P000.0280;15887 P000.0271"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-550689) 16777216, degreeTerms% "03641 1;03642 -1;12198 -1;14102 -2;15260 -1;14301 -1;15288 -2;15699 -1;14389 -1;15565 -2;15819 -1;15694 -1;15832 -2;15887 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03642 P000.0281;12198 P000.0282;14102 P000.0260;14102 P000.0283;15260 P000.0261;14301 P000.0275;15288 P000.0262;15288 P000.0276;15699 P000.0263;14389 P000.0284;15565 P000.0268;15565 P000.0285;15819 P000.0269;15694 P000.0279;15832 P000.0270;15832 P000.0280;15887 P000.0271"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03641 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-550689) 16777216, degreeTerms% "03641 1;03642 -1;12198 -1;14102 -2;15260 -1;14301 -1;15288 -2;15699 -1;14389 -1;15565 -2;15819 -1;15694 -1;15832 -2;15887 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03642 P000.0281;12198 P000.0282;14102 P000.0260;14102 P000.0283;15260 P000.0261;14301 P000.0275;15288 P000.0262;15288 P000.0276;15699 P000.0263;14389 P000.0284;15565 P000.0268;15565 P000.0285;15819 P000.0269;15694 P000.0279;15832 P000.0270;15832 P000.0280;15887 P000.0271"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1496029) 33554432, degreeTerms% "03653 1;03661 -1;09364 -1;11611 -2;11908 -1;14109 -2;15264 -4;15704 -2;15571 -1;15822 -2;15891 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03661 P000.0272;09364 P000.0256;11611 P000.0257;11611 P000.0258;11908 P000.0259;14109 P000.0260;15264 P000.0261;15264 P000.0262;15704 P000.0263;14109 P000.0264;15264 P000.0265;15264 P000.0266;15704 P000.0267;15571 P000.0268;15822 P000.0286;15822 P000.0270;15891 P000.0271"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-882995) 67108864, degreeTerms% "03653 1;03657 -1;09382 -1;11611 -1;11655 -1;11908 -1;14150 -2;15264 -2;15314 -2;15704 -2;15603 -1;15822 -1;15848 -1;15891 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03657 P000.0287;09382 P000.0288;11611 P000.0257;11655 P000.0274;11908 P000.0259;14150 P000.0283;15264 P000.0261;15314 P000.0276;15704 P000.0263;14150 P000.0289;15264 P000.0265;15314 P000.0278;15704 P000.0267;15603 P000.0285;15822 P000.0286;15848 P000.0280;15891 P000.0271"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-882995) 67108864, degreeTerms% "03653 1;03657 -1;09382 -1;11611 -1;11655 -1;11908 -1;14150 -2;15264 -2;15314 -2;15704 -2;15603 -1;15822 -1;15848 -1;15891 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03657 P000.0287;09382 P000.0288;11611 P000.0257;11655 P000.0274;11908 P000.0259;14150 P000.0283;15264 P000.0261;15314 P000.0276;15704 P000.0263;14150 P000.0289;15264 P000.0265;15314 P000.0278;15704 P000.0267;15603 P000.0285;15822 P000.0286;15848 P000.0280;15891 P000.0271"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-756919) 67108864, degreeTerms% "03653 1;03654 -1;12204 -1;14109 -1;14150 -2;15264 -2;15314 -1;15704 -1;14394 -1;15571 -1;15603 -2;15822 -2;15848 -1;15891 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03654 P000.0281;12204 P000.0282;14109 P000.0260;14150 P000.0283;15264 P000.0261;14150 P000.0275;15264 P000.0262;15314 P000.0276;15704 P000.0263;14394 P000.0284;15571 P000.0268;15603 P000.0285;15822 P000.0286;15603 P000.0279;15822 P000.0270;15848 P000.0280;15891 P000.0271"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03653 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-756919) 67108864, degreeTerms% "03653 1;03654 -1;12204 -1;14109 -1;14150 -2;15264 -2;15314 -1;15704 -1;14394 -1;15571 -1;15603 -2;15822 -2;15848 -1;15891 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03654 P000.0281;12204 P000.0282;14109 P000.0260;14150 P000.0283;15264 P000.0261;14150 P000.0275;15264 P000.0262;15314 P000.0276;15704 P000.0263;14394 P000.0284;15571 P000.0268;15603 P000.0285;15822 P000.0286;15603 P000.0279;15822 P000.0270;15848 P000.0280;15891 P000.0271"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-198991) 33554432, degreeTerms% "03665 1;03680 -1;09369 -1;11617 -1;11642 -1;11912 -1;14057 -1;15264 -1;15295 -1;15709 -1;14115 -1;15271 -1;15307 -1;15716 -1;15520 -1;15822 -1;15843 -1;15896 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03680 P000.0272;09369 P000.0256;11617 P000.0257;11642 P000.0258;11912 P000.0259;14057 P000.0260;15264 P000.0290;15295 P000.0262;15709 P000.0263;14115 P000.0264;15271 P000.0291;15307 P000.0266;15716 P000.0267;15520 P000.0268;15822 P000.0269;15843 P000.0292;15896 P000.0271"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1107171) 33554432, degreeTerms% "03665 1;03675 -1;09388 -1;11617 -1;11673 -1;11912 -1;14129 -1;15264 -1;15338 -1;15709 -1;14157 -1;15271 -1;15345 -1;15716 -1;15582 -1;15822 -1;15861 -1;15896 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03675 P000.0272;09388 P000.0288;11617 P000.0257;11673 P000.0274;11912 P000.0259;14129 P000.0283;15264 P000.0290;15338 P000.0276;15709 P000.0263;14157 P000.0289;15271 P000.0291;15345 P000.0278;15716 P000.0267;15582 P000.0285;15822 P000.0269;15861 P000.0280;15896 P000.0271"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1537983) 67108864, degreeTerms% "03665 1;03671 -1;09461 -1;11642 -1;11673 -1;11912 -1;14261 -1;15295 -1;15338 -1;15709 -1;14307 -1;15307 -1;15345 -1;15716 -1;15670 -1;15843 -1;15861 -1;15896 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03671 P000.0272;09461 P000.0273;11642 P000.0258;11673 P000.0274;11912 P000.0259;14261 P000.0275;15295 P000.0262;15338 P000.0276;15709 P000.0263;14307 P000.0277;15307 P000.0266;15345 P000.0278;15716 P000.0267;15670 P000.0279;15843 P000.0292;15861 P000.0280;15896 P000.0271"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-33455) 4194304, degreeTerms% "03665 1;03668 -1;12155 -1;14057 -1;14129 -1;15264 -1;14261 -1;15295 -1;15338 -1;15709 -1;14361 -1;15520 -1;15582 -1;15822 -1;15670 -1;15843 -1;15861 -1;15896 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03668 P000.0272;12155 P000.0282;14057 P000.0260;14129 P000.0283;15264 P000.0290;14261 P000.0275;15295 P000.0262;15338 P000.0276;15709 P000.0263;14361 P000.0284;15520 P000.0268;15582 P000.0285;15822 P000.0269;15670 P000.0279;15843 P000.0292;15861 P000.0280;15896 P000.0271"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03665 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1558363) 67108864, degreeTerms% "03665 1;03666 -1;12210 -1;14115 -1;14157 -1;15271 -1;14307 -1;15307 -1;15345 -1;15716 -1;14361 -1;15520 -1;15582 -1;15822 -1;15670 -1;15843 -1;15861 -1;15896 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03666 P000.0272;12210 P000.0293;14115 P000.0264;14157 P000.0289;15271 P000.0291;14307 P000.0277;15307 P000.0266;15345 P000.0278;15716 P000.0267;14361 P000.0284;15520 P000.0268;15582 P000.0285;15822 P000.0269;15670 P000.0279;15843 P000.0292;15861 P000.0280;15896 P000.0271"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1927553) 67108864, degreeTerms% "03686 1;03696 -1;09395 -1;11630 -1;11660 -1;11918 -1;14136 -1;15278 -1;15320 -1;15722 -1;14164 -1;15282 -1;15331 -1;15728 -1;15589 -1;15828 -1;15857 -1;15905 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03696 P000.0255;09395 P000.0256;11630 P000.0257;11660 P000.0258;11918 P000.0259;14136 P000.0260;15278 P000.0261;15320 P000.0262;15722 P000.0263;14164 P000.0264;15282 P000.0265;15331 P000.0266;15728 P000.0267;15589 P000.0268;15828 P000.0269;15857 P000.0270;15905 P000.0271"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1927553) 67108864, degreeTerms% "03686 1;03696 -1;09395 -1;11630 -1;11660 -1;11918 -1;14136 -1;15278 -1;15320 -1;15722 -1;14164 -1;15282 -1;15331 -1;15728 -1;15589 -1;15828 -1;15857 -1;15905 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03696 P000.0255;09395 P000.0256;11630 P000.0257;11660 P000.0258;11918 P000.0259;14136 P000.0260;15278 P000.0261;15320 P000.0262;15722 P000.0263;14164 P000.0264;15282 P000.0265;15331 P000.0266;15728 P000.0267;15589 P000.0268;15828 P000.0269;15857 P000.0270;15905 P000.0271"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1785957) 33554432, degreeTerms% "03686 1;03692 -1;09419 -1;11660 -2;11918 -1;14089 -1;15320 -2;15722 -1;14196 -1;15331 -2;15728 -1;15559 -1;15857 -2;15905 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03692 P000.0272;09419 P000.0273;11660 P000.0258;11660 P000.0274;11918 P000.0259;14089 P000.0275;15320 P000.0262;15320 P000.0276;15722 P000.0263;14196 P000.0277;15331 P000.0266;15331 P000.0278;15728 P000.0267;15559 P000.0279;15857 P000.0270;15857 P000.0280;15905 P000.0271"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1950455) 67108864, degreeTerms% "03686 1;03689 -1;12168 -1;14136 -2;15278 -1;14089 -1;15320 -2;15722 -1;14368 -1;15589 -2;15828 -1;15559 -1;15857 -2;15905 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03689 P000.0272;12168 P000.0294;14136 P000.0260;14136 P000.0283;15278 P000.0261;14089 P000.0275;15320 P000.0262;15320 P000.0276;15722 P000.0263;14368 P000.0295;15589 P000.0268;15589 P000.0285;15828 P000.0269;15559 P000.0279;15857 P000.0270;15857 P000.0280;15905 P000.0271"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03686 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7611649) 67108864, degreeTerms% "03686 1;03687 -1;12217 -1;14164 -2;15282 -1;14196 -1;15331 -2;15728 -1;14368 -1;15589 -2;15828 -1;15559 -1;15857 -2;15905 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03687 P000.0272;12217 P000.0293;14164 P000.0264;14164 P000.0289;15282 P000.0265;14196 P000.0277;15331 P000.0266;15331 P000.0278;15728 P000.0267;14368 P000.0295;15589 P000.0268;15589 P000.0285;15828 P000.0269;15559 P000.0279;15857 P000.0270;15857 P000.0280;15905 P000.0271"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2671129) 67108864, degreeTerms% "03702 1;03713 -1;09402 -1;11680 -2;11923 -1;14051 -1;15288 -2;15738 -1;14171 -1;15359 -2;15779 -1;15509 -1;15832 -2;15911 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03713 P000.0272;09402 P000.0256;11680 P000.0257;11680 P000.0258;11923 P000.0259;14051 P000.0260;15288 P000.0290;15288 P000.0296;15738 P000.0263;14171 P000.0264;15359 P000.0291;15359 P000.0297;15779 P000.0267;15509 P000.0268;15832 P000.0269;15832 P000.0292;15911 P000.0271"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-543599) 16777216, degreeTerms% "03702 1;03708 -1;09468 -1;11680 -1;11750 -1;11923 -1;14241 -1;15288 -1;15402 -1;15738 -1;14314 -1;15359 -1;15412 -1;15779 -1;15632 -1;15832 -1;15875 -1;15911 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03708 P000.0287;09468 P000.0288;11680 P000.0257;11750 P000.0274;11923 P000.0259;14241 P000.0283;15288 P000.0290;15402 P000.0276;15738 P000.0263;14314 P000.0289;15359 P000.0291;15412 P000.0278;15779 P000.0267;15632 P000.0285;15832 P000.0269;15875 P000.0298;15911 P000.0271"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-543599) 16777216, degreeTerms% "03702 1;03708 -1;09468 -1;11680 -1;11750 -1;11923 -1;14241 -1;15288 -1;15402 -1;15738 -1;14314 -1;15359 -1;15412 -1;15779 -1;15632 -1;15832 -1;15875 -1;15911 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03708 P000.0287;09468 P000.0288;11680 P000.0257;11750 P000.0274;11923 P000.0259;14241 P000.0283;15288 P000.0290;15402 P000.0276;15738 P000.0263;14314 P000.0289;15359 P000.0291;15412 P000.0278;15779 P000.0267;15632 P000.0285;15832 P000.0269;15875 P000.0298;15911 P000.0271"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2041575) 67108864, degreeTerms% "03702 1;03705 -1;12137 -1;14051 -1;14241 -2;15288 -2;15402 -1;15738 -1;14327 -1;15509 -1;15632 -2;15832 -2;15875 -1;15911 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03705 P000.0272;12137 P000.0282;14051 P000.0260;14241 P000.0283;15288 P000.0290;14241 P000.0275;15288 P000.0296;15402 P000.0276;15738 P000.0263;14327 P000.0284;15509 P000.0268;15632 P000.0285;15832 P000.0269;15632 P000.0279;15832 P000.0292;15875 P000.0298;15911 P000.0271"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03702 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1802355) 67108864, degreeTerms% "03702 1;03703 -1;12223 -1;14171 -1;14314 -2;15359 -2;15412 -1;15779 -1;14327 -1;15509 -1;15632 -2;15832 -2;15875 -1;15911 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03703 P000.0272;12223 P000.0293;14171 P000.0264;14314 P000.0289;15359 P000.0291;14314 P000.0277;15359 P000.0297;15412 P000.0278;15779 P000.0267;14327 P000.0284;15509 P000.0268;15632 P000.0285;15832 P000.0269;15632 P000.0279;15832 P000.0292;15875 P000.0298;15911 P000.0271"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-320535) 16777216, degreeTerms% "03718 1;03726 -1;09408 -1;11687 -2;11928 -1;14064 -2;15300 -4;15749 -2;15515 -1;15838 -2;15916 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03726 P000.0272;09408 P000.0256;11687 P000.0257;11687 P000.0258;11928 P000.0259;14064 P000.0260;15300 P000.0290;15300 P000.0296;15749 P000.0263;14064 P000.0264;15300 P000.0291;15300 P000.0297;15749 P000.0267;15515 P000.0268;15838 P000.0269;15838 P000.0292;15916 P000.0271"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2060251) 67108864, degreeTerms% "03718 1;03722 -1;09475 -1;11687 -1;11756 -1;11928 -1;14268 -2;15300 -2;15406 -2;15749 -2;15652 -1;15838 -1;15879 -1;15916 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03722 P000.0287;09475 P000.0288;11687 P000.0257;11756 P000.0274;11928 P000.0259;14268 P000.0283;15300 P000.0290;15406 P000.0276;15749 P000.0263;14268 P000.0289;15300 P000.0291;15406 P000.0278;15749 P000.0267;15652 P000.0285;15838 P000.0269;15879 P000.0280;15916 P000.0271"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2060251) 67108864, degreeTerms% "03718 1;03722 -1;09475 -1;11687 -1;11756 -1;11928 -1;14268 -2;15300 -2;15406 -2;15749 -2;15652 -1;15838 -1;15879 -1;15916 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03722 P000.0287;09475 P000.0288;11687 P000.0257;11756 P000.0274;11928 P000.0259;14268 P000.0283;15300 P000.0290;15406 P000.0276;15749 P000.0263;14268 P000.0289;15300 P000.0291;15406 P000.0278;15749 P000.0267;15652 P000.0285;15838 P000.0269;15879 P000.0280;15916 P000.0271"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01392
end

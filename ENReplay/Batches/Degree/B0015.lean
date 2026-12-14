module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1577389) 67108864, degreeTerms% "02292 1;02298 -1;05888 -1;06817 -1;08915 -1;09364 -1;08921 -1;09369 -1;12143 -1;12240 -1;13034 -1;13195 -1;13833 -1;14109 -1;13839 -1;14115 -1;14333 -1;14425 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02298 P003.1057;05888 P003.1040;06817 P003.1025;08915 P003.1041;09364 P003.1027;08921 P003.1042;09369 P003.1029;12143 P003.1043;12240 P003.1031;13034 P003.1058;13195 P003.1033;13833 P003.1045;14109 P003.1035;13839 P003.1046;14115 P003.1037;14333 P003.1047;14425 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1577389) 67108864, degreeTerms% "02292 1;02298 -1;05888 -1;06817 -1;08915 -1;09364 -1;08921 -1;09369 -1;12143 -1;12240 -1;13034 -1;13195 -1;13833 -1;14109 -1;13839 -1;14115 -1;14333 -1;14425 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02298 P003.1057;05888 P003.1040;06817 P003.1025;08915 P003.1041;09364 P003.1027;08921 P003.1042;09369 P003.1029;12143 P003.1043;12240 P003.1031;13034 P003.1058;13195 P003.1033;13833 P003.1045;14109 P003.1035;13839 P003.1046;14115 P003.1037;14333 P003.1047;14425 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-139255) 33554432, degreeTerms% "02292 1;02295 -1;05912 -1;06862 -1;08921 -2;09369 -2;12143 -1;12240 -1;13062 -1;13240 -1;13839 -2;14115 -2;14333 -1;14425 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02295 P003.1018;05912 P003.1059;06862 P003.1028;08921 P003.1042;09369 P003.1029;08921 P003.1050;09369 P003.1030;12143 P003.1043;12240 P003.1031;13062 P003.1054;13240 P003.1036;13839 P003.1046;14115 P003.1037;13839 P003.1052;14115 P003.1038;14333 P003.1047;14425 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02292 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2239337) 16777216, degreeTerms% "02292 1;02293 -1;11988 -1;12476 -1;13034 -2;13195 -2;13833 -1;14109 -1;13062 -1;13240 -1;13839 -2;14115 -2;14333 -1;14425 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02293 P003.1018;11988 P003.1053;12476 P003.1032;13034 P003.1058;13195 P003.1033;13034 P003.1051;13195 P003.1034;13833 P003.1045;14109 P003.1035;13062 P003.1054;13240 P003.1036;13839 P003.1046;14115 P003.1037;13839 P003.1052;14115 P003.1038;14333 P003.1047;14425 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2328787) 33554432, degreeTerms% "02308 1;02319 -1;04652 -1;06830 -1;06875 -2;09376 -2;09413 -1;12245 -1;12450 -1;13202 -1;13246 -2;14122 -2;14177 -1;14431 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02319 P003.1018;04652 P003.1024;06830 P003.1025;06875 P003.1026;09376 P003.1027;06875 P003.1028;09376 P003.1029;09413 P003.1030;12245 P003.1031;12450 P003.1032;13202 P003.1033;13246 P003.1034;14122 P003.1035;13246 P003.1036;14122 P003.1037;14177 P003.1038;14431 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2966335) 67108864, degreeTerms% "02308 1;02315 -1;05895 -1;06830 -1;08928 -2;09376 -2;12149 -1;12245 -1;13041 -1;13202 -1;13846 -2;14122 -2;14339 -1;14431 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02315 P003.1018;05895 P003.1040;06830 P003.1025;08928 P003.1041;09376 P003.1027;08928 P003.1042;09376 P003.1029;12149 P003.1043;12245 P003.1031;13041 P003.1058;13202 P003.1033;13846 P003.1045;14122 P003.1035;13846 P003.1046;14122 P003.1037;14339 P003.1047;14431 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-574601) 67108864, degreeTerms% "02308 1;02311 -1;05918 -1;06875 -1;08928 -1;09376 -1;08976 -1;09413 -1;12149 -1;12245 -1;13068 -1;13246 -1;13846 -1;14122 -1;13901 -1;14177 -1;14339 -1;14431 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02311 P003.1048;05918 P003.1049;06875 P003.1026;08928 P003.1041;09376 P003.1027;08976 P003.1050;09413 P003.1030;12149 P003.1043;12245 P003.1031;13068 P003.1051;13246 P003.1034;13846 P003.1045;14122 P003.1035;13901 P003.1052;14177 P003.1038;14339 P003.1047;14431 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-574601) 67108864, degreeTerms% "02308 1;02311 -1;05918 -1;06875 -1;08928 -1;09376 -1;08976 -1;09413 -1;12149 -1;12245 -1;13068 -1;13246 -1;13846 -1;14122 -1;13901 -1;14177 -1;14339 -1;14431 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02311 P003.1048;05918 P003.1049;06875 P003.1026;08928 P003.1041;09376 P003.1027;08976 P003.1050;09413 P003.1030;12149 P003.1043;12245 P003.1031;13068 P003.1051;13246 P003.1034;13846 P003.1045;14122 P003.1035;13901 P003.1052;14177 P003.1038;14339 P003.1047;14431 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02308 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4163645) 67108864, degreeTerms% "02308 1;02309 -1;11953 -1;12450 -1;13041 -1;13202 -1;13068 -2;13246 -2;13846 -2;14122 -2;13901 -1;14177 -1;14339 -1;14431 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02309 P003.1018;11953 P003.1053;12450 P003.1032;13041 P003.1058;13202 P003.1033;13068 P003.1051;13246 P003.1034;13846 P003.1045;14122 P003.1035;13068 P003.1054;13246 P003.1036;13846 P003.1046;14122 P003.1037;13901 P003.1052;14177 P003.1038;14339 P003.1047;14431 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2495453) 67108864, degreeTerms% "00697 1;00700 -1;02339 -1;03296 -1;03403 -1;03657 -1;03458 -1;03675 -1;03740 -1;03771 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00700 P001.0480;02339 P003.1022;03296 P003.1019;03403 P003.1013;03657 P000.0272;03458 P003.1023;03675 P003.1021;03740 P003.1016;03771 P003.1017"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-714949) 33554432, degreeTerms% "00697 1;00709 -1;02298 -1;03296 -1;03292 -1;03657 -1;03359 -1;03675 -1;03668 -1;03771 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00709 P001.0480;02298 P003.1018;03292 P000.0174;03296 P003.1019;03657 P000.0272;03359 P003.1020;03668 P003.1015;03675 P003.1021;03771 P003.1017"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-660113) 33554432, degreeTerms% "00697 1;00703 -1;02330 -1;03403 -1;03292 -1;03657 -1;03446 -1;03740 -1;03668 -1;03771 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00703 P001.0480;02330 P003.1012;03292 P000.0174;03403 P003.1013;03657 P000.0272;03446 P003.1014;03668 P003.1015;03740 P003.1016;03771 P003.1017"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2847295) 67108864, degreeTerms% "00697 1;00698 -1;02407 -1;03458 -1;03359 -1;03675 -1;03446 -1;03740 -1;03668 -1;03771 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00698 P001.0480;02407 P003.1056;03359 P003.1020;03446 P003.1014;03668 P003.1015;03458 P003.1023;03675 P003.1021;03740 P003.1016;03771 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-545717) 33554432, degreeTerms% "02324 1;02339 -1;04658 -1;06836 -1;06882 -1;09382 -1;06903 -1;09388 -1;09425 -1;12250 -1;12486 -1;13220 -1;13267 -1;14150 -1;13281 -1;14157 -1;14202 -1;14453 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02339 P003.1018;04658 P003.1024;06836 P003.1025;06882 P003.1026;09382 P003.1027;06903 P003.1028;09388 P003.1029;09425 P003.1030;12250 P003.1031;12486 P003.1032;13220 P003.1033;13267 P003.1034;14150 P003.1035;13281 P003.1036;14157 P003.1037;14202 P003.1038;14453 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (26155) 33554432, degreeTerms% "02324 1;02334 -1;05888 -1;06836 -1;08935 -1;09382 -1;08942 -1;09388 -1;12155 -1;12250 -1;13034 -1;13220 -1;13874 -1;14150 -1;13881 -1;14157 -1;14361 -1;14453 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02334 P003.1018;05888 P003.1060;06836 P003.1025;08935 P003.1041;09382 P003.1027;08942 P003.1042;09388 P003.1029;12155 P003.1043;12250 P003.1031;13034 P003.1044;13220 P003.1033;13874 P003.1045;14150 P003.1035;13881 P003.1046;14157 P003.1037;14361 P003.1047;14453 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-728691) 67108864, degreeTerms% "02324 1;02330 -1;05925 -1;06882 -1;08935 -1;09382 -1;08988 -1;09425 -1;12155 -1;12250 -1;13089 -1;13267 -1;13874 -1;14150 -1;13926 -1;14202 -1;14361 -1;14453 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02330 P003.1018;05925 P003.1049;06882 P003.1026;08935 P003.1041;09382 P003.1027;08988 P003.1050;09425 P003.1030;12155 P003.1043;12250 P003.1031;13089 P003.1061;13267 P003.1034;13874 P003.1045;14150 P003.1035;13926 P003.1052;14202 P003.1038;14361 P003.1047;14453 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1323295) 67108864, degreeTerms% "02324 1;02327 -1;05941 -1;06903 -1;08942 -1;09388 -1;08988 -1;09425 -1;12155 -1;12250 -1;13098 -1;13281 -1;13881 -1;14157 -1;13926 -1;14202 -1;14361 -1;14453 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02327 P003.1018;05941 P003.1059;06903 P003.1028;08942 P003.1042;09388 P003.1029;08988 P003.1050;09425 P003.1030;12155 P003.1043;12250 P003.1031;13098 P003.1054;13281 P003.1036;13881 P003.1046;14157 P003.1037;13926 P003.1052;14202 P003.1038;14361 P003.1047;14453 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02324 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8957) 4194304, degreeTerms% "02324 1;02325 -1;11994 -1;12486 -1;13034 -1;13220 -1;13089 -1;13267 -1;13874 -1;14150 -1;13098 -1;13281 -1;13881 -1;14157 -1;13926 -1;14202 -1;14361 -1;14453 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02325 P003.1018;11994 P003.1053;12486 P003.1032;13034 P003.1044;13220 P003.1033;13089 P003.1061;13267 P003.1034;13874 P003.1045;14150 P003.1035;13098 P003.1054;13281 P003.1036;13881 P003.1046;14157 P003.1037;13926 P003.1052;14202 P003.1038;14361 P003.1047;14453 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2362449) 16777216, degreeTerms% "00718 1;00719 -1;02356 -1;03330 -1;03416 -2;03696 -2;03692 -1;03782 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00719 P001.0480;02356 P003.1062;03416 P003.1020;03416 P003.1014;03692 P003.1015;03330 P003.1023;03696 P003.1063;03696 P003.1064;03782 P003.1017"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1108635) 4194304, degreeTerms% "00718 1;00721 -1;02352 -1;03330 -1;03412 -2;03696 -2;03689 -1;03782 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00721 P001.0480;02352 P003.1065;03412 P003.1019;03412 P003.1013;03689 P000.0272;03330 P003.1023;03696 P003.1063;03696 P003.1064;03782 P003.1017"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (150831) 8388608, degreeTerms% "00718 1;00723 -1;02348 -1;03416 -1;03412 -1;03696 -1;03326 -1;03692 -1;03689 -1;03782 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00723 P003.1066;02348 P003.1018;03326 P000.0174;03412 P003.1019;03689 P000.0272;03416 P003.1020;03692 P003.1015;03696 P003.1063;03782 P003.1017"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (150831) 8388608, degreeTerms% "00718 1;00723 -1;02348 -1;03416 -1;03412 -1;03696 -1;03326 -1;03692 -1;03689 -1;03782 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00723 P003.1066;02348 P003.1018;03326 P000.0174;03412 P003.1019;03689 P000.0272;03416 P003.1020;03692 P003.1015;03696 P003.1063;03782 P003.1017"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-451221) 16777216, degreeTerms% "02345 1;02356 -1;04664 -1;06849 -1;06889 -2;09395 -2;09419 -1;12256 -1;12492 -1;13227 -1;13274 -2;14164 -2;14196 -1;14460 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02356 P003.1018;04664 P003.1024;06849 P003.1025;06889 P003.1026;09395 P003.1027;06889 P003.1028;09395 P003.1029;09419 P003.1030;12256 P003.1031;12492 P003.1032;13227 P003.1033;13274 P003.1034;14164 P003.1035;13274 P003.1036;14164 P003.1037;14196 P003.1038;14460 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2413483) 67108864, degreeTerms% "02345 1;02352 -1;05901 -1;06849 -1;08956 -2;09395 -2;12168 -1;12256 -1;13051 -1;13227 -1;13888 -2;14164 -2;14368 -1;14460 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02352 P003.1018;05901 P003.1040;06849 P003.1025;08956 P003.1041;09395 P003.1027;08956 P003.1042;09395 P003.1029;12168 P003.1043;12256 P003.1031;13051 P003.1044;13227 P003.1033;13888 P003.1045;14164 P003.1035;13888 P003.1046;14164 P003.1037;14368 P003.1047;14460 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-254981) 67108864, degreeTerms% "02345 1;02348 -1;05930 -1;06889 -1;08956 -1;09395 -1;08982 -1;09419 -1;12168 -1;12256 -1;13094 -1;13274 -1;13888 -1;14164 -1;13920 -1;14196 -1;14368 -1;14460 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02348 P003.1048;05930 P003.1049;06889 P003.1026;08956 P003.1041;09395 P003.1027;08982 P003.1050;09419 P003.1030;12168 P003.1043;12256 P003.1031;13094 P003.1067;13274 P003.1034;13888 P003.1045;14164 P003.1035;13920 P003.1052;14196 P003.1038;14368 P003.1047;14460 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-254981) 67108864, degreeTerms% "02345 1;02348 -1;05930 -1;06889 -1;08956 -1;09395 -1;08982 -1;09419 -1;12168 -1;12256 -1;13094 -1;13274 -1;13888 -1;14164 -1;13920 -1;14196 -1;14368 -1;14460 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02348 P003.1048;05930 P003.1049;06889 P003.1026;08956 P003.1041;09395 P003.1027;08982 P003.1050;09419 P003.1030;12168 P003.1043;12256 P003.1031;13094 P003.1067;13274 P003.1034;13888 P003.1045;14164 P003.1035;13920 P003.1052;14196 P003.1038;14368 P003.1047;14460 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02345 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-986209) 67108864, degreeTerms% "02345 1;02346 -1;12001 -1;12492 -1;13051 -1;13227 -1;13094 -2;13274 -2;13888 -2;14164 -2;13920 -1;14196 -1;14368 -1;14460 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02346 P003.1018;12001 P003.1053;12492 P003.1032;13051 P003.1044;13227 P003.1033;13094 P003.1067;13274 P003.1034;13888 P003.1045;14164 P003.1035;13094 P003.1068;13274 P003.1036;13888 P003.1046;14164 P003.1037;13920 P003.1052;14196 P003.1038;14368 P003.1047;14460 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1880875) 33554432, degreeTerms% "02361 1;02368 -1;04669 -1;06941 -3;09439 -3;12262 -1;12445 -1;13288 -3;14209 -3;14466 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02368 P003.1018;04669 P003.1024;06941 P003.1025;06941 P003.1026;09439 P003.1027;06941 P003.1028;09439 P003.1029;09439 P003.1030;12262 P003.1031;12445 P003.1032;13288 P003.1033;13288 P003.1034;14209 P003.1035;13288 P003.1036;14209 P003.1037;14209 P003.1038;14466 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-947765) 67108864, degreeTerms% "02361 1;02364 -1;05948 -1;06941 -1;09002 -2;09439 -2;12181 -1;12262 -1;13105 -1;13288 -1;13933 -2;14209 -2;14374 -1;14466 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02364 P003.1069;05948 P003.1040;06941 P003.1025;09002 P003.1041;09439 P003.1027;09002 P003.1042;09439 P003.1029;12181 P003.1043;12262 P003.1031;13105 P003.1058;13288 P003.1033;13933 P003.1045;14209 P003.1035;13933 P003.1046;14209 P003.1037;14374 P003.1047;14466 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-947765) 67108864, degreeTerms% "02361 1;02364 -1;05948 -1;06941 -1;09002 -2;09439 -2;12181 -1;12262 -1;13105 -1;13288 -1;13933 -2;14209 -2;14374 -1;14466 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02364 P003.1069;05948 P003.1040;06941 P003.1025;09002 P003.1041;09439 P003.1027;09002 P003.1042;09439 P003.1029;12181 P003.1043;12262 P003.1031;13105 P003.1058;13288 P003.1033;13933 P003.1045;14209 P003.1035;13933 P003.1046;14209 P003.1037;14374 P003.1047;14466 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-947765) 67108864, degreeTerms% "02361 1;02364 -1;05948 -1;06941 -1;09002 -2;09439 -2;12181 -1;12262 -1;13105 -1;13288 -1;13933 -2;14209 -2;14374 -1;14466 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02364 P003.1069;05948 P003.1040;06941 P003.1025;09002 P003.1041;09439 P003.1027;09002 P003.1042;09439 P003.1029;12181 P003.1043;12262 P003.1031;13105 P003.1058;13288 P003.1033;13933 P003.1045;14209 P003.1035;13933 P003.1046;14209 P003.1037;14374 P003.1047;14466 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02361 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (558793) 67108864, degreeTerms% "02361 1;02362 -1;11943 -1;12445 -1;13105 -3;13288 -3;13933 -3;14209 -3;14374 -1;14466 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02362 P003.1018;11943 P003.1053;12445 P003.1032;13105 P003.1058;13288 P003.1033;13105 P003.1051;13288 P003.1034;13933 P003.1045;14209 P003.1035;13105 P003.1054;13288 P003.1036;13933 P003.1046;14209 P003.1037;13933 P003.1052;14209 P003.1038;14374 P003.1047;14466 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3226967) 67108864, degreeTerms% "02372 1;02383 -1;04678 -1;06947 -2;09444 -1;06960 -1;09449 -2;12266 -1;12465 -1;13306 -2;14228 -1;13313 -1;14234 -2;14475 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02383 P003.1018;04678 P003.1024;06947 P003.1025;06947 P003.1026;09444 P003.1027;06960 P003.1028;09449 P003.1029;09449 P003.1030;12266 P003.1031;12465 P003.1032;13306 P003.1033;13306 P003.1034;14228 P003.1035;13313 P003.1036;14234 P003.1037;14234 P003.1038;14475 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2021633) 67108864, degreeTerms% "02372 1;02378 -1;05934 -1;06947 -1;09008 -1;09444 -1;09014 -1;09449 -1;12186 -1;12266 -1;13075 -1;13306 -1;13952 -1;14228 -1;13958 -1;14234 -1;14383 -1;14475 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02378 P003.1057;05934 P003.1060;06947 P003.1025;09008 P003.1041;09444 P003.1027;09014 P003.1042;09449 P003.1029;12186 P003.1043;12266 P003.1031;13075 P003.1044;13306 P003.1033;13952 P003.1045;14228 P003.1035;13958 P003.1046;14234 P003.1037;14383 P003.1047;14475 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2021633) 67108864, degreeTerms% "02372 1;02378 -1;05934 -1;06947 -1;09008 -1;09444 -1;09014 -1;09449 -1;12186 -1;12266 -1;13075 -1;13306 -1;13952 -1;14228 -1;13958 -1;14234 -1;14383 -1;14475 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02378 P003.1057;05934 P003.1060;06947 P003.1025;09008 P003.1041;09444 P003.1027;09014 P003.1042;09449 P003.1029;12186 P003.1043;12266 P003.1031;13075 P003.1044;13306 P003.1033;13952 P003.1045;14228 P003.1035;13958 P003.1046;14234 P003.1037;14383 P003.1047;14475 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (536153) 67108864, degreeTerms% "02372 1;02375 -1;05958 -1;06960 -1;09014 -2;09449 -2;12186 -1;12266 -1;13121 -1;13313 -1;13958 -2;14234 -2;14383 -1;14475 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02375 P003.1018;05958 P003.1059;06960 P003.1028;09014 P003.1042;09449 P003.1029;09014 P003.1050;09449 P003.1030;12186 P003.1043;12266 P003.1031;13121 P003.1054;13313 P003.1036;13958 P003.1046;14234 P003.1037;13958 P003.1052;14234 P003.1038;14383 P003.1047;14475 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02372 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-284467) 67108864, degreeTerms% "02372 1;02373 -1;11959 -1;12465 -1;13075 -2;13306 -2;13952 -1;14228 -1;13121 -1;13313 -1;13958 -2;14234 -2;14383 -1;14475 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02373 P003.1018;11959 P003.1053;12465 P003.1032;13075 P003.1044;13306 P003.1033;13075 P003.1061;13306 P003.1034;13952 P003.1045;14228 P003.1035;13121 P003.1054;13313 P003.1036;13958 P003.1046;14234 P003.1037;13958 P003.1052;14234 P003.1038;14383 P003.1047;14475 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5309689) 67108864, degreeTerms% "00678 1;00679 -1;02399 -1;03345 -2;03645 -1;03515 -1;03708 -2;03760 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00679 P001.0480;02399 P003.1056;03345 P003.1020;03345 P003.1014;03645 P003.1015;03515 P003.1023;03708 P003.1021;03708 P003.1016;03760 P003.1070"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-87411) 33554432, degreeTerms% "00678 1;00684 -1;02279 -1;03345 -1;03277 -1;03645 -1;03338 -1;03708 -1;03642 -1;03760 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00684 P003.1066;02279 P003.1018;03277 P000.0174;03338 P003.1019;03642 P000.0281;03345 P003.1020;03645 P003.1015;03708 P003.1021;03760 P003.1070"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-87411) 33554432, degreeTerms% "00678 1;00684 -1;02279 -1;03345 -1;03277 -1;03645 -1;03338 -1;03708 -1;03642 -1;03760 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00684 P003.1066;02279 P003.1018;03277 P000.0174;03338 P003.1019;03642 P000.0281;03345 P003.1020;03645 P003.1015;03708 P003.1021;03760 P003.1070"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3968169) 67108864, degreeTerms% "00678 1;00681 -1;02391 -1;03515 -1;03338 -2;03708 -2;03642 -1;03760 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00681 P001.0480;02391 P003.1022;03338 P003.1019;03338 P003.1013;03642 P000.0281;03515 P003.1023;03708 P003.1021;03708 P003.1016;03760 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2658643) 33554432, degreeTerms% "02388 1;02399 -1;04684 -1;06966 -2;09456 -1;07005 -1;09468 -2;12271 -1;12506 -1;13363 -2;14301 -1;13383 -1;14314 -2;14481 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02399 P003.1018;04684 P003.1024;06966 P003.1025;06966 P003.1026;09456 P003.1027;07005 P003.1028;09468 P003.1029;09468 P003.1030;12271 P003.1031;12506 P003.1032;13363 P003.1033;13363 P003.1034;14301 P003.1035;13383 P003.1036;14314 P003.1037;14314 P003.1038;14481 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (543811) 33554432, degreeTerms% "02388 1;02394 -1;05905 -1;06966 -1;09028 -1;09456 -1;09048 -1;09468 -1;12198 -1;12271 -1;13055 -1;13363 -1;14025 -1;14301 -1;14038 -1;14314 -1;14389 -1;14481 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02394 P003.1057;05905 P003.1060;06966 P003.1025;09028 P003.1041;09456 P003.1027;09048 P003.1042;09468 P003.1029;12198 P003.1043;12271 P003.1031;13055 P003.1044;13363 P003.1033;14025 P003.1045;14301 P003.1035;14038 P003.1046;14314 P003.1037;14389 P003.1047;14481 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (543811) 33554432, degreeTerms% "02388 1;02394 -1;05905 -1;06966 -1;09028 -1;09456 -1;09048 -1;09468 -1;12198 -1;12271 -1;13055 -1;13363 -1;14025 -1;14301 -1;14038 -1;14314 -1;14389 -1;14481 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02394 P003.1057;05905 P003.1060;06966 P003.1025;09028 P003.1041;09456 P003.1027;09048 P003.1042;09468 P003.1029;12198 P003.1043;12271 P003.1031;13055 P003.1044;13363 P003.1033;14025 P003.1045;14301 P003.1035;14038 P003.1046;14314 P003.1037;14389 P003.1047;14481 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-163945) 16777216, degreeTerms% "02388 1;02391 -1;05964 -1;07005 -1;09048 -2;09468 -2;12198 -1;12271 -1;13135 -1;13383 -1;14038 -2;14314 -2;14389 -1;14481 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02391 P003.1018;05964 P003.1059;07005 P003.1028;09048 P003.1042;09468 P003.1029;09048 P003.1050;09468 P003.1030;12198 P003.1043;12271 P003.1031;13135 P003.1071;13383 P003.1036;14038 P003.1046;14314 P003.1037;14038 P003.1052;14314 P003.1038;14389 P003.1047;14481 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02388 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3017581) 67108864, degreeTerms% "02388 1;02389 -1;12007 -1;12506 -1;13055 -2;13363 -2;14025 -1;14301 -1;13135 -1;13383 -1;14038 -2;14314 -2;14389 -1;14481 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02389 P003.1018;12007 P003.1053;12506 P003.1032;13055 P003.1044;13363 P003.1033;13055 P003.1061;13363 P003.1034;14025 P003.1045;14301 P003.1035;13135 P003.1071;13383 P003.1036;14038 P003.1046;14314 P003.1037;14038 P003.1052;14314 P003.1038;14389 P003.1047;14481 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2004139) 33554432, degreeTerms% "00694 1;00695 -1;02415 -1;03363 -1;03453 -2;03671 -2;03736 -1;03768 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00695 P001.0480;02415 P003.1056;03363 P003.1020;03453 P003.1014;03671 P003.1015;03453 P003.1023;03671 P003.1021;03736 P003.1016;03768 P003.1070"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1188133) 67108864, degreeTerms% "00694 1;00707 -1;02295 -1;03363 -1;03289 -2;03671 -2;03654 -1;03768 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00707 P001.0480;02295 P003.1018;03289 P000.0174;03289 P003.1019;03654 P000.0281;03363 P003.1020;03671 P003.1015;03671 P003.1021;03768 P003.1070"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1288977) 67108864, degreeTerms% "00694 1;00698 -1;02327 -1;03453 -1;03289 -1;03671 -1;03396 -1;03736 -1;03654 -1;03768 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00698 P003.1055;02327 P003.1012;03289 P000.0174;03396 P003.1013;03654 P000.0281;03453 P003.1014;03671 P003.1015;03736 P003.1016;03768 P003.1070"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1288977) 67108864, degreeTerms% "00694 1;00698 -1;02327 -1;03453 -1;03289 -1;03671 -1;03396 -1;03736 -1;03654 -1;03768 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00698 P003.1055;02327 P003.1012;03289 P000.0174;03396 P003.1013;03654 P000.0281;03453 P003.1014;03671 P003.1015;03736 P003.1016;03768 P003.1070"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-965451) 33554432, degreeTerms% "02404 1;02415 -1;04689 -1;06973 -1;06986 -2;09461 -2;09481 -1;12276 -1;12511 -1;13370 -1;13376 -2;14307 -2;14321 -1;14486 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02415 P003.1018;04689 P003.1024;06973 P003.1025;06986 P003.1026;09461 P003.1027;06986 P003.1028;09461 P003.1029;09481 P003.1030;12276 P003.1031;12511 P003.1032;13370 P003.1033;13376 P003.1034;14307 P003.1035;13376 P003.1036;14307 P003.1037;14321 P003.1038;14486 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (397831) 67108864, degreeTerms% "02404 1;02411 -1;05912 -1;06973 -1;09034 -2;09461 -2;12204 -1;12276 -1;13062 -1;13370 -1;14031 -2;14307 -2;14394 -1;14486 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02411 P003.1018;05912 P003.1060;06973 P003.1025;09034 P003.1041;09461 P003.1027;09034 P003.1042;09461 P003.1029;12204 P003.1043;12276 P003.1031;13062 P003.1044;13370 P003.1033;14031 P003.1045;14307 P003.1035;14031 P003.1046;14307 P003.1037;14394 P003.1047;14486 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (103187) 16777216, degreeTerms% "02404 1;02407 -1;05941 -1;06986 -1;09034 -1;09461 -1;09062 -1;09481 -1;12204 -1;12276 -1;13098 -1;13376 -1;14031 -1;14307 -1;14045 -1;14321 -1;14394 -1;14486 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02407 P003.1048;05941 P003.1072;06986 P003.1026;09034 P003.1041;09461 P003.1027;09062 P003.1050;09481 P003.1030;12204 P003.1043;12276 P003.1031;13098 P003.1061;13376 P003.1034;14031 P003.1045;14307 P003.1035;14045 P003.1052;14321 P003.1038;14394 P003.1047;14486 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (103187) 16777216, degreeTerms% "02404 1;02407 -1;05941 -1;06986 -1;09034 -1;09461 -1;09062 -1;09481 -1;12204 -1;12276 -1;13098 -1;13376 -1;14031 -1;14307 -1;14045 -1;14321 -1;14394 -1;14486 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02407 P003.1048;05941 P003.1072;06986 P003.1026;09034 P003.1041;09461 P003.1027;09062 P003.1050;09481 P003.1030;12204 P003.1043;12276 P003.1031;13098 P003.1061;13376 P003.1034;14031 P003.1045;14307 P003.1035;14045 P003.1052;14321 P003.1038;14394 P003.1047;14486 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02404 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1372055) 16777216, degreeTerms% "02404 1;02405 -1;12013 -1;12511 -1;13062 -1;13370 -1;13098 -2;13376 -2;14031 -2;14307 -2;14045 -1;14321 -1;14394 -1;14486 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02405 P003.1018;12013 P003.1053;12511 P003.1032;13062 P003.1044;13370 P003.1033;13098 P003.1061;13376 P003.1034;14031 P003.1045;14307 P003.1035;13098 P003.1071;13376 P003.1036;14031 P003.1046;14307 P003.1037;14045 P003.1052;14321 P003.1038;14394 P003.1047;14486 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2094637) 67108864, degreeTerms% "02420 1;02431 -1;04852 -1;07297 -1;07325 -2;10051 -2;12445 -1;13139 -1;07356 -1;12471 -1;10138 -2;13233 -2;13288 -1;14552 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02431 P003.1073;04852 P003.1074;07297 P003.1075;07325 P003.1076;10051 P003.1077;07325 P003.1078;10051 P003.1079;12445 P003.1080;13139 P003.1081;07356 P003.1082;12471 P003.1083;10138 P003.1084;13233 P003.1085;10138 P003.1086;13233 P003.1087;13288 P003.1088;14552 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (299353) 67108864, degreeTerms% "02420 1;02427 -1;06069 -1;07297 -1;09612 -2;10051 -2;12830 -1;13139 -1;12372 -1;12471 -1;12874 -2;13233 -2;14491 -1;14552 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02427 P003.1073;06069 P003.1090;07297 P003.1075;09612 P003.1091;10051 P003.1077;09612 P003.1092;10051 P003.1079;12830 P003.1093;13139 P003.1081;12372 P003.1094;12471 P003.1083;12874 P003.1095;13233 P003.1085;12874 P003.1096;13233 P003.1087;14491 P003.1097;14552 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (563199) 67108864, degreeTerms% "02420 1;02423 -1;06162 -1;07325 -1;09612 -1;10051 -1;12335 -1;12445 -1;12830 -1;13139 -1;09666 -1;10138 -1;12874 -1;13233 -1;12929 -1;13288 -1;14491 -1;14552 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02423 P003.1098;06162 P003.1099;07325 P003.1076;09612 P003.1091;10051 P003.1077;12335 P003.1100;12445 P003.1080;12830 P003.1093;13139 P003.1081;09666 P003.1101;10138 P003.1084;12874 P003.1095;13233 P003.1085;12929 P003.1102;13288 P003.1088;14491 P003.1097;14552 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (563199) 67108864, degreeTerms% "02420 1;02423 -1;06162 -1;07325 -1;09612 -1;10051 -1;12335 -1;12445 -1;12830 -1;13139 -1;09666 -1;10138 -1;12874 -1;13233 -1;12929 -1;13288 -1;14491 -1;14552 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02423 P003.1098;06162 P003.1099;07325 P003.1076;09612 P003.1091;10051 P003.1077;12335 P003.1100;12445 P003.1080;12830 P003.1093;13139 P003.1081;09666 P003.1101;10138 P003.1084;12874 P003.1095;13233 P003.1085;12929 P003.1102;13288 P003.1088;14491 P003.1097;14552 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02420 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2824191) 67108864, degreeTerms% "02420 1;02421 -1;06189 -1;07356 -1;12372 -1;12471 -1;09666 -2;10138 -2;12874 -2;13233 -2;12929 -1;13288 -1;14491 -1;14552 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02421 P003.1073;06189 P003.1103;07356 P003.1082;12372 P003.1094;12471 P003.1083;09666 P003.1101;10138 P003.1084;12874 P003.1095;13233 P003.1085;09666 P003.1104;10138 P003.1086;12874 P003.1096;13233 P003.1087;12929 P003.1102;13288 P003.1088;14491 P003.1097;14552 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1579455) 33554432, degreeTerms% "02436 1;02445 -1;04858 -1;07302 -2;10058 -1;07336 -2;10070 -2;12450 -2;13151 -2;10145 -1;13246 -2;14558 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02445 P003.1073;04858 P003.1074;07302 P003.1075;07302 P003.1076;10058 P003.1077;07336 P003.1078;10070 P003.1079;12450 P003.1080;13151 P003.1081;07336 P003.1082;12450 P003.1083;10070 P003.1084;13151 P003.1085;10145 P003.1086;13246 P003.1087;13246 P003.1088;14558 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-257659) 33554432, degreeTerms% "02436 1;02440 -1;06087 -1;07302 -1;09619 -1;10058 -1;09624 -1;10070 -1;12836 -2;13151 -2;12341 -1;12450 -1;12887 -1;13246 -1;14497 -1;14558 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02440 P003.1105;06087 P003.1090;07302 P003.1075;09619 P003.1091;10058 P003.1077;09624 P003.1092;10070 P003.1079;12836 P003.1093;13151 P003.1081;12341 P003.1094;12450 P003.1083;12836 P003.1095;13151 P003.1085;12887 P003.1096;13246 P003.1087;14497 P003.1097;14558 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-257659) 33554432, degreeTerms% "02436 1;02440 -1;06087 -1;07302 -1;09619 -1;10058 -1;12341 -1;12450 -1;12836 -2;13151 -2;09624 -1;10070 -1;12887 -1;13246 -1;14497 -1;14558 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02440 P003.1105;06087 P003.1090;07302 P003.1075;09619 P003.1091;10058 P003.1077;09624 P003.1092;10070 P003.1079;12836 P003.1093;13151 P003.1081;12341 P003.1094;12450 P003.1083;12836 P003.1095;13151 P003.1085;12887 P003.1096;13246 P003.1087;14497 P003.1097;14558 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02436 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3031253) 67108864, degreeTerms% "02436 1;02437 -1;06175 -1;07336 -1;09624 -1;10070 -1;12341 -1;12450 -1;12836 -1;13151 -1;09673 -1;10145 -1;12887 -2;13246 -2;14497 -1;14558 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02437 P003.1105;06175 P003.1106;07336 P003.1078;09624 P003.1092;10070 P003.1079;12341 P003.1100;12450 P003.1080;12836 P003.1093;13151 P003.1081;09673 P003.1104;10145 P003.1086;12887 P003.1096;13246 P003.1087;12887 P003.1102;13246 P003.1088;14497 P003.1097;14558 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01008
end

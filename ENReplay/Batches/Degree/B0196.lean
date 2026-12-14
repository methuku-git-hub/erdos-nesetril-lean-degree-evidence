module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12480
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-262891) 67108864, degreeTerms% "10467 1;10468 -1;28150 -1;28792 -1;32714 -1;32964 -1;29379 -1;30075 -1;33939 -1;34203 -1;37110 -1;37401 -1;39273 -1;39612 -1;37609 -1;37704 -1;40011 -1;40208 -1;39140 -1;41000 -1;41148 -1;41275 -1;41192 -1;41362 -1;41930 -1;41987 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10468 B12480.69;28150 B12480.132;28792 B12480.86;32714 B12480.110;32964 B12480.87;29379 B12480.122;30075 B12480.88;33939 B12480.111;34203 B12480.89;37110 B12480.128;37401 B12480.90;39273 B12480.112;39612 B12480.91;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;39140 B12480.131;41000 B12480.94;41148 B12480.114;41275 B12480.95;41192 B12480.124;41362 B12480.96;41930 B12480.115;41987 B12480.97;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B12480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (363655) 33554432, degreeTerms% "10474 1;10480 -1;18746 -1;20511 -1;20559 -1;21309 -1;27336 -1;29425 -1;29503 -1;31939 -1;28609 -1;30051 -1;32921 -1;34140 -1;37328 -1;37665 -1;39539 -1;40122 -1;28796 -1;32979 -1;30100 -1;34231 -1;37394 -1;39630 -1;37709 -1;40214 -1;41034 -1;41300 -1;41374 -1;41989 -1;42157 -1;42412 -1;42524 -1;42749 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10480 B12480.69;18746 B12480.70;20511 B12480.71;20559 B12480.72;21309 B12480.73;27336 B12480.139;29425 B12480.75;29503 B12480.76;31939 B12480.77;28609 B12480.78;30051 B12480.79;32921 B12480.80;34140 B12480.81;37328 B12480.82;37665 B12480.83;39539 B12480.84;40122 B12480.85;28796 B12480.86;32979 B12480.87;30100 B12480.88;34231 B12480.89;37394 B12480.140;39630 B12480.91;37709 B12480.92;40214 B12480.93;41034 B12480.94;41300 B12480.95;41374 B12480.141;41989 B12480.142;42157 B12480.98;42412 B12480.99;42524 B12480.100;42749 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (8375) 33554432, degreeTerms% "10474 1;10479 -1;19183 -1;20511 -1;21155 -1;21309 -1;27913 -1;29425 -1;31781 -1;31939 -1;28016 -1;30051 -1;33497 -1;34140 -1;35807 -1;37665 -1;39953 -1;40122 -1;32729 -1;32979 -1;33954 -1;34231 -1;39279 -1;39630 -1;40017 -1;40214 -1;41156 -1;41300 -1;41939 -1;41989 -1;42347 -1;42412 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10479 B12480.69;19183 B12480.102;20511 B12480.71;21155 B12480.103;21309 B12480.73;27913 B12480.104;29425 B12480.75;31781 B12480.105;31939 B12480.77;28016 B12480.106;30051 B12480.79;33497 B12480.107;34140 B12480.81;35807 B12480.108;37665 B12480.83;39953 B12480.109;40122 B12480.85;32729 B12480.110;32979 B12480.87;33954 B12480.111;34231 B12480.89;39279 B12480.112;39630 B12480.91;40017 B12480.113;40214 B12480.93;41156 B12480.133;41300 B12480.95;41939 B12480.134;41989 B12480.142;42347 B12480.116;42412 B12480.99;42629 B12480.117;42749 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (109687) 67108864, degreeTerms% "10474 1;10478 -1;19645 -1;20559 -1;21155 -1;21309 -1;29014 -1;29503 -1;31781 -1;31939 -1;32663 -1;32921 -1;33497 -1;34140 -1;39201 -1;39539 -1;39953 -1;40122 -1;29398 -1;30100 -1;33954 -1;34231 -1;37614 -1;37709 -1;40017 -1;40214 -1;41219 -1;41374 -1;41939 -1;41989 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10478 B12480.69;19645 B12480.118;20559 B12480.72;21155 B12480.103;21309 B12480.73;29014 B12480.119;29503 B12480.76;31781 B12480.105;31939 B12480.77;32663 B12480.120;32921 B12480.80;33497 B12480.107;34140 B12480.81;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;29398 B12480.122;30100 B12480.88;33954 B12480.111;34231 B12480.89;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B12480.142;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-198739) 33554432, degreeTerms% "10474 1;10477 -1;25783 -1;27336 -1;27913 -1;29425 -1;29014 -1;29503 -1;31781 -1;31939 -1;33172 -1;37328 -1;35807 -1;37665 -1;39201 -1;39539 -1;39953 -1;40122 -1;37091 -1;37394 -1;39279 -1;39630 -1;37614 -1;37709 -1;40017 -1;40214 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10477 B12480.69;25783 B12480.126;27336 B12480.139;27913 B12480.104;29425 B12480.75;29014 B12480.119;29503 B12480.76;31781 B12480.105;31939 B12480.77;33172 B12480.127;37328 B12480.82;35807 B12480.108;37665 B12480.83;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;37091 B12480.128;37394 B12480.140;39279 B12480.112;39630 B12480.91;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-114577) 67108864, degreeTerms% "10474 1;10476 -1;26646 -1;28609 -1;28016 -1;30051 -1;32663 -1;32921 -1;33497 -1;34140 -1;33172 -1;37328 -1;35807 -1;37665 -1;39201 -1;39539 -1;39953 -1;40122 -1;39186 -1;41034 -1;41156 -1;41300 -1;41219 -1;41374 -1;41939 -1;41989 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10476 B12480.69;26646 B12480.130;28609 B12480.78;28016 B12480.106;30051 B12480.79;32663 B12480.120;32921 B12480.80;33497 B12480.107;34140 B12480.81;33172 B12480.127;37328 B12480.82;35807 B12480.108;37665 B12480.83;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;39186 B12480.131;41034 B12480.94;41156 B12480.133;41300 B12480.95;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B12480.142;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-15363) 1048576, degreeTerms% "10474 1;10475 -1;28154 -1;28796 -1;32729 -1;32979 -1;29398 -1;30100 -1;33954 -1;34231 -1;37091 -1;37394 -1;39279 -1;39630 -1;37614 -1;37709 -1;40017 -1;40214 -1;39186 -1;41034 -1;41156 -1;41300 -1;41219 -1;41374 -1;41939 -1;41989 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10475 B12480.69;28154 B12480.132;28796 B12480.86;32729 B12480.110;32979 B12480.87;29398 B12480.122;30100 B12480.88;33954 B12480.111;34231 B12480.89;37091 B12480.128;37394 B12480.140;39279 B12480.112;39630 B12480.91;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;39186 B12480.131;41034 B12480.94;41156 B12480.133;41300 B12480.95;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B12480.142;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-467333) 16777216, degreeTerms% "10481 1;10487 -1;18747 -1;20512 -1;20561 -1;21311 -1;27338 -1;29427 -1;29506 -1;31941 -1;28600 -1;30033 -1;32912 -1;34130 -1;37329 -1;37666 -1;39540 -1;40123 -1;28798 -1;32980 -1;30101 -1;34232 -1;37398 -1;39632 -1;37711 -1;40216 -1;41017 -1;41290 -1;41375 -1;41990 -1;42158 -1;42413 -1;42526 -1;42750 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10487 B12480.69;18747 B12480.70;20512 B12480.71;20561 B12480.72;21311 B12480.73;27338 B12480.139;29427 B12480.75;29506 B12480.76;31941 B12480.77;28600 B12480.78;30033 B12480.79;32912 B12480.80;34130 B12480.81;37329 B12480.82;37666 B12480.83;39540 B12480.84;40123 B12480.85;28798 B12480.86;32980 B12480.87;30101 B12480.88;34232 B12480.89;37398 B12480.140;39632 B12480.91;37711 B12480.92;40216 B12480.93;41017 B12480.94;41290 B12480.95;41375 B12480.96;41990 B12480.97;42158 B12480.98;42413 B12480.99;42526 B12480.100;42750 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3212087) 67108864, degreeTerms% "10481 1;10486 -1;19184 -1;20512 -1;21156 -1;21311 -1;27914 -1;29427 -1;31782 -1;31941 -1;28011 -1;30033 -1;33491 -1;34130 -1;35809 -1;37666 -1;39954 -1;40123 -1;32730 -1;32980 -1;33955 -1;34232 -1;39281 -1;39632 -1;40019 -1;40216 -1;41151 -1;41290 -1;41933 -1;41990 -1;42348 -1;42413 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10486 B12480.69;19184 B12480.102;20512 B12480.71;21156 B12480.103;21311 B12480.73;27914 B12480.104;29427 B12480.75;31782 B12480.105;31941 B12480.77;28011 B12480.106;30033 B12480.79;33491 B12480.107;34130 B12480.81;35809 B12480.108;37666 B12480.83;39954 B12480.109;40123 B12480.85;32730 B12480.110;32980 B12480.87;33955 B12480.111;34232 B12480.89;39281 B12480.112;39632 B12480.91;40019 B12480.113;40216 B12480.93;41151 B12480.133;41290 B12480.95;41933 B12480.134;41990 B12480.97;42348 B12480.116;42413 B12480.99;42630 B12480.117;42750 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8461) 262144, degreeTerms% "10481 1;10485 -1;19647 -1;20561 -1;21156 -1;21311 -1;29016 -1;29506 -1;31782 -1;31941 -1;32654 -1;32912 -1;33491 -1;34130 -1;39202 -1;39540 -1;39954 -1;40123 -1;29399 -1;30101 -1;33955 -1;34232 -1;37616 -1;37711 -1;40019 -1;40216 -1;41210 -1;41375 -1;41933 -1;41990 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10485 B12480.69;19647 B12480.118;20561 B12480.72;21156 B12480.103;21311 B12480.73;29016 B12480.119;29506 B12480.76;31782 B12480.105;31941 B12480.77;32654 B12480.120;32912 B12480.80;33491 B12480.107;34130 B12480.81;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;29399 B12480.122;30101 B12480.88;33955 B12480.111;34232 B12480.89;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B12480.97;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-297217) 16777216, degreeTerms% "10481 1;10484 -1;25788 -1;27338 -1;27914 -1;29427 -1;29016 -1;29506 -1;31782 -1;31941 -1;33175 -1;37329 -1;35809 -1;37666 -1;39202 -1;39540 -1;39954 -1;40123 -1;37094 -1;37398 -1;39281 -1;39632 -1;37616 -1;37711 -1;40019 -1;40216 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10484 B12480.69;25788 B12480.126;27338 B12480.139;27914 B12480.104;29427 B12480.75;29016 B12480.119;29506 B12480.76;31782 B12480.105;31941 B12480.77;33175 B12480.127;37329 B12480.82;35809 B12480.108;37666 B12480.83;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;37094 B12480.128;37398 B12480.140;39281 B12480.112;39632 B12480.91;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1241209) 67108864, degreeTerms% "10481 1;10483 -1;26604 -1;28600 -1;28011 -1;30033 -1;32654 -1;32912 -1;33491 -1;34130 -1;33175 -1;37329 -1;35809 -1;37666 -1;39202 -1;39540 -1;39954 -1;40123 -1;39132 -1;41017 -1;41151 -1;41290 -1;41210 -1;41375 -1;41933 -1;41990 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10483 B12480.69;26604 B12480.130;28600 B12480.78;28011 B12480.106;30033 B12480.79;32654 B12480.120;32912 B12480.80;33491 B12480.107;34130 B12480.81;33175 B12480.127;37329 B12480.82;35809 B12480.108;37666 B12480.83;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;39132 B12480.131;41017 B12480.94;41151 B12480.133;41290 B12480.95;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B12480.97;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1296485) 33554432, degreeTerms% "10481 1;10482 -1;28155 -1;28798 -1;32730 -1;32980 -1;29399 -1;30101 -1;33955 -1;34232 -1;37094 -1;37398 -1;39281 -1;39632 -1;37616 -1;37711 -1;40019 -1;40216 -1;39132 -1;41017 -1;41151 -1;41290 -1;41210 -1;41375 -1;41933 -1;41990 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10482 B12480.69;28155 B12480.132;28798 B12480.86;32730 B12480.110;32980 B12480.87;29399 B12480.122;30101 B12480.88;33955 B12480.111;34232 B12480.89;37094 B12480.128;37398 B12480.140;39281 B12480.112;39632 B12480.91;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;39132 B12480.131;41017 B12480.94;41151 B12480.133;41290 B12480.95;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B12480.97;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3607) 1048576, degreeTerms% "10488 1;10494 -1;18748 -1;20513 -1;20560 -1;21312 -1;27339 -1;29428 -1;29505 -1;31942 -1;28611 -1;30052 -1;32922 -1;34141 -1;37331 -1;37667 -1;39541 -1;40124 -1;28777 -1;32970 -1;30081 -1;34221 -1;37395 -1;39631 -1;37710 -1;40215 -1;41026 -1;41301 -1;41369 -1;41991 -1;42159 -1;42414 -1;42525 -1;42751 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10494 B12480.69;18748 B12480.70;20513 B12480.71;20560 B12480.72;21312 B12480.73;27339 B12480.139;29428 B12480.75;29505 B12480.76;31942 B12480.77;28611 B12480.78;30052 B12480.79;32922 B12480.80;34141 B12480.81;37331 B12480.82;37667 B12480.83;39541 B12480.84;40124 B12480.85;28777 B12480.86;32970 B12480.87;30081 B12480.88;34221 B12480.89;37395 B12480.140;39631 B12480.91;37710 B12480.92;40215 B12480.93;41026 B12480.94;41301 B12480.95;41369 B12480.141;41991 B12480.142;42159 B12480.98;42414 B12480.99;42525 B12480.100;42751 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-521049) 33554432, degreeTerms% "10488 1;10493 -1;19185 -1;20513 -1;21157 -1;21312 -1;27915 -1;29428 -1;31783 -1;31942 -1;28017 -1;30052 -1;33498 -1;34141 -1;35811 -1;37667 -1;39955 -1;40124 -1;32720 -1;32970 -1;33945 -1;34221 -1;39280 -1;39631 -1;40018 -1;40215 -1;41157 -1;41301 -1;41940 -1;41991 -1;42349 -1;42414 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10493 B12480.69;19185 B12480.102;20513 B12480.71;21157 B12480.103;21312 B12480.73;27915 B12480.104;29428 B12480.75;31783 B12480.105;31942 B12480.77;28017 B12480.106;30052 B12480.79;33498 B12480.107;34141 B12480.81;35811 B12480.108;37667 B12480.83;39955 B12480.109;40124 B12480.85;32720 B12480.110;32970 B12480.87;33945 B12480.111;34221 B12480.89;39280 B12480.112;39631 B12480.91;40018 B12480.113;40215 B12480.93;41157 B12480.114;41301 B12480.95;41940 B12480.115;41991 B12480.142;42349 B12480.116;42414 B12480.99;42631 B12480.117;42751 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1943585) 67108864, degreeTerms% "10488 1;10492 -1;19646 -1;20560 -1;21157 -1;21312 -1;29015 -1;29505 -1;31783 -1;31942 -1;32664 -1;32922 -1;33498 -1;34141 -1;39203 -1;39541 -1;39955 -1;40124 -1;29387 -1;30081 -1;33945 -1;34221 -1;37615 -1;37710 -1;40018 -1;40215 -1;41200 -1;41369 -1;41940 -1;41991 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10492 B12480.69;19646 B12480.118;20560 B12480.72;21157 B12480.103;21312 B12480.73;29015 B12480.119;29505 B12480.76;31783 B12480.105;31942 B12480.77;32664 B12480.120;32922 B12480.80;33498 B12480.107;34141 B12480.81;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;29387 B12480.122;30081 B12480.88;33945 B12480.111;34221 B12480.89;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B12480.142;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2597087) 67108864, degreeTerms% "10488 1;10491 -1;25789 -1;27339 -1;27915 -1;29428 -1;29015 -1;29505 -1;31783 -1;31942 -1;33181 -1;37331 -1;35811 -1;37667 -1;39203 -1;39541 -1;39955 -1;40124 -1;37092 -1;37395 -1;39280 -1;39631 -1;37615 -1;37710 -1;40018 -1;40215 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10491 B12480.69;25789 B12480.126;27339 B12480.139;27915 B12480.104;29428 B12480.75;29015 B12480.119;29505 B12480.76;31783 B12480.105;31942 B12480.77;33181 B12480.127;37331 B12480.82;35811 B12480.108;37667 B12480.83;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;37092 B12480.128;37395 B12480.140;39280 B12480.112;39631 B12480.91;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-757661) 33554432, degreeTerms% "10488 1;10490 -1;26647 -1;28611 -1;28017 -1;30052 -1;32664 -1;32922 -1;33498 -1;34141 -1;33181 -1;37331 -1;35811 -1;37667 -1;39203 -1;39541 -1;39955 -1;40124 -1;39166 -1;41026 -1;41157 -1;41301 -1;41200 -1;41369 -1;41940 -1;41991 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10490 B12480.69;26647 B12480.130;28611 B12480.78;28017 B12480.106;30052 B12480.79;32664 B12480.120;32922 B12480.80;33498 B12480.107;34141 B12480.81;33181 B12480.127;37331 B12480.82;35811 B12480.108;37667 B12480.83;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;39166 B12480.131;41026 B12480.94;41157 B12480.114;41301 B12480.95;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B12480.142;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1077591) 16777216, degreeTerms% "10488 1;10489 -1;28137 -1;28777 -1;32720 -1;32970 -1;29387 -1;30081 -1;33945 -1;34221 -1;37092 -1;37395 -1;39280 -1;39631 -1;37615 -1;37710 -1;40018 -1;40215 -1;39166 -1;41026 -1;41157 -1;41301 -1;41200 -1;41369 -1;41940 -1;41991 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10489 B12480.69;28137 B12480.132;28777 B12480.86;32720 B12480.110;32970 B12480.87;29387 B12480.122;30081 B12480.88;33945 B12480.111;34221 B12480.89;37092 B12480.128;37395 B12480.140;39280 B12480.112;39631 B12480.91;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;39166 B12480.131;41026 B12480.94;41157 B12480.114;41301 B12480.95;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B12480.142;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2635707) 67108864, degreeTerms% "10495 1;10501 -1;18750 -1;20514 -1;20562 -1;21313 -1;27344 -1;29429 -1;29507 -1;31943 -1;28612 -1;30036 -1;32923 -1;34142 -1;37333 -1;37669 -1;39542 -1;40126 -1;28799 -1;32981 -1;30102 -1;34233 -1;37400 -1;39633 -1;37712 -1;40217 -1;41035 -1;41303 -1;41377 -1;41996 -1;42163 -1;42418 -1;42530 -1;42752 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10501 B12480.69;18750 B12480.70;20514 B12480.71;20562 B12480.72;21313 B12480.73;27344 B12480.139;29429 B12480.75;29507 B12480.76;31943 B12480.77;28612 B12480.78;30036 B12480.135;32923 B12480.80;34142 B12480.81;37333 B12480.82;37669 B12480.83;39542 B12480.84;40126 B12480.85;28799 B12480.86;32981 B12480.87;30102 B12480.88;34233 B12480.89;37400 B12480.140;39633 B12480.91;37712 B12480.92;40217 B12480.93;41035 B12480.94;41303 B12480.95;41377 B12480.141;41996 B12480.142;42163 B12480.98;42418 B12480.99;42530 B12480.100;42752 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-566573) 33554432, degreeTerms% "10495 1;10500 -1;19157 -1;20514 -1;21139 -1;21313 -1;27892 -1;29429 -1;31784 -1;31943 -1;27981 -1;30036 -1;33457 -1;34142 -1;35800 -1;37669 -1;39956 -1;40126 -1;32731 -1;32981 -1;33938 -1;34233 -1;39282 -1;39633 -1;40020 -1;40217 -1;41159 -1;41303 -1;41942 -1;41996 -1;42353 -1;42418 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10500 B12480.69;19157 B12480.102;20514 B12480.71;21139 B12480.143;21313 B12480.73;27892 B12480.104;29429 B12480.75;31784 B12480.105;31943 B12480.77;27981 B12480.106;30036 B12480.135;33457 B12480.107;34142 B12480.81;35800 B12480.108;37669 B12480.83;39956 B12480.109;40126 B12480.85;32731 B12480.110;32981 B12480.87;33938 B12480.144;34233 B12480.89;39282 B12480.112;39633 B12480.91;40020 B12480.113;40217 B12480.93;41159 B12480.133;41303 B12480.95;41942 B12480.134;41996 B12480.142;42353 B12480.116;42418 B12480.99;42632 B12480.117;42752 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-382427) 67108864, degreeTerms% "10495 1;10499 -1;19610 -1;20562 -1;21139 -1;21313 -1;29017 -1;29507 -1;31784 -1;31943 -1;32665 -1;32923 -1;33457 -1;34142 -1;39204 -1;39542 -1;39956 -1;40126 -1;29353 -1;30102 -1;33938 -1;34233 -1;37617 -1;37712 -1;40020 -1;40217 -1;41220 -1;41377 -1;41942 -1;41996 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10499 B12480.69;19610 B12480.118;20562 B12480.72;21139 B12480.143;21313 B12480.73;29017 B12480.119;29507 B12480.76;31784 B12480.105;31943 B12480.77;32665 B12480.120;32923 B12480.80;33457 B12480.107;34142 B12480.81;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;29353 B12480.122;30102 B12480.88;33938 B12480.144;34233 B12480.89;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B12480.142;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (601673) 67108864, degreeTerms% "10495 1;10498 -1;25790 -1;27344 -1;27892 -1;29429 -1;29017 -1;29507 -1;31784 -1;31943 -1;33180 -1;37333 -1;35800 -1;37669 -1;39204 -1;39542 -1;39956 -1;40126 -1;37095 -1;37400 -1;39282 -1;39633 -1;37617 -1;37712 -1;40020 -1;40217 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10498 B12480.69;25790 B12480.126;27344 B12480.139;27892 B12480.104;29429 B12480.75;29017 B12480.119;29507 B12480.76;31784 B12480.105;31943 B12480.77;33180 B12480.127;37333 B12480.82;35800 B12480.108;37669 B12480.83;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;37095 B12480.128;37400 B12480.140;39282 B12480.112;39633 B12480.91;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-582531) 33554432, degreeTerms% "10495 1;10497 -1;26639 -1;28612 -1;27981 -1;30036 -1;32665 -1;32923 -1;33457 -1;34142 -1;33180 -1;37333 -1;35800 -1;37669 -1;39204 -1;39542 -1;39956 -1;40126 -1;39184 -1;41035 -1;41159 -1;41303 -1;41220 -1;41377 -1;41942 -1;41996 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10497 B12480.69;26639 B12480.130;28612 B12480.78;27981 B12480.106;30036 B12480.135;32665 B12480.120;32923 B12480.80;33457 B12480.107;34142 B12480.81;33180 B12480.127;37333 B12480.82;35800 B12480.108;37669 B12480.83;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;39184 B12480.131;41035 B12480.94;41159 B12480.133;41303 B12480.95;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B12480.142;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-387271) 33554432, degreeTerms% "10495 1;10496 -1;28156 -1;28799 -1;32731 -1;32981 -1;29353 -1;30102 -1;33938 -1;34233 -1;37095 -1;37400 -1;39282 -1;39633 -1;37617 -1;37712 -1;40020 -1;40217 -1;39184 -1;41035 -1;41159 -1;41303 -1;41220 -1;41377 -1;41942 -1;41996 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10496 B12480.69;28156 B12480.132;28799 B12480.86;32731 B12480.110;32981 B12480.87;29353 B12480.122;30102 B12480.88;33938 B12480.144;34233 B12480.89;37095 B12480.128;37400 B12480.140;39282 B12480.112;39633 B12480.91;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;39184 B12480.131;41035 B12480.94;41159 B12480.133;41303 B12480.95;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B12480.142;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-187007) 33554432, degreeTerms% "10502 1;10508 -1;18751 -1;20515 -1;20565 -1;21314 -1;27341 -1;29430 -1;29511 -1;31944 -1;28613 -1;30045 -1;32924 -1;34144 -1;37332 -1;37657 -1;39543 -1;40127 -1;28804 -1;32985 -1;30107 -1;34239 -1;37402 -1;39637 -1;37715 -1;40221 -1;41037 -1;41304 -1;41383 -1;41997 -1;42164 -1;42419 -1;42533 -1;42753 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10508 B12480.69;18751 B12480.70;20515 B12480.71;20565 B12480.72;21314 B12480.73;27341 B12480.139;29430 B12480.75;29511 B12480.76;31944 B12480.77;28613 B12480.78;30045 B12480.135;32924 B12480.80;34144 B12480.81;37332 B12480.82;37657 B12480.136;39543 B12480.84;40127 B12480.85;28804 B12480.86;32985 B12480.87;30107 B12480.88;34239 B12480.89;37402 B12480.140;39637 B12480.91;37715 B12480.92;40221 B12480.93;41037 B12480.94;41304 B12480.95;41383 B12480.141;41997 B12480.142;42164 B12480.98;42419 B12480.99;42533 B12480.100;42753 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-213775) 33554432, degreeTerms% "10502 1;10507 -1;19165 -1;20515 -1;21144 -1;21314 -1;27883 -1;29430 -1;31785 -1;31944 -1;27990 -1;30045 -1;33476 -1;34144 -1;35778 -1;37657 -1;39957 -1;40127 -1;32736 -1;32985 -1;33960 -1;34239 -1;39286 -1;39637 -1;40025 -1;40221 -1;41160 -1;41304 -1;41943 -1;41997 -1;42354 -1;42419 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10507 B12480.69;19165 B12480.102;20515 B12480.71;21144 B12480.103;21314 B12480.73;27883 B12480.104;29430 B12480.75;31785 B12480.105;31944 B12480.77;27990 B12480.106;30045 B12480.135;33476 B12480.107;34144 B12480.81;35778 B12480.108;37657 B12480.136;39957 B12480.109;40127 B12480.85;32736 B12480.110;32985 B12480.87;33960 B12480.111;34239 B12480.89;39286 B12480.112;39637 B12480.91;40025 B12480.113;40221 B12480.93;41160 B12480.133;41304 B12480.95;41943 B12480.134;41997 B12480.142;42354 B12480.116;42419 B12480.99;42633 B12480.117;42753 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-873545) 33554432, degreeTerms% "10502 1;10506 -1;19648 -1;20565 -1;21144 -1;21314 -1;29020 -1;29511 -1;31785 -1;31944 -1;32666 -1;32924 -1;33476 -1;34144 -1;39205 -1;39543 -1;39957 -1;40127 -1;29402 -1;30107 -1;33960 -1;34239 -1;37620 -1;37715 -1;40025 -1;40221 -1;41225 -1;41383 -1;41943 -1;41997 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10506 B12480.69;19648 B12480.118;20565 B12480.72;21144 B12480.103;21314 B12480.73;29020 B12480.119;29511 B12480.76;31785 B12480.105;31944 B12480.77;32666 B12480.120;32924 B12480.80;33476 B12480.107;34144 B12480.81;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;29402 B12480.122;30107 B12480.88;33960 B12480.111;34239 B12480.89;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B12480.142;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (216661) 33554432, degreeTerms% "10502 1;10505 -1;25784 -1;27341 -1;27883 -1;29430 -1;29020 -1;29511 -1;31785 -1;31944 -1;33162 -1;37332 -1;35778 -1;37657 -1;39205 -1;39543 -1;39957 -1;40127 -1;37093 -1;37402 -1;39286 -1;39637 -1;37620 -1;37715 -1;40025 -1;40221 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10505 B12480.69;25784 B12480.126;27341 B12480.139;27883 B12480.104;29430 B12480.75;29020 B12480.119;29511 B12480.76;31785 B12480.105;31944 B12480.77;33162 B12480.127;37332 B12480.82;35778 B12480.108;37657 B12480.136;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;37093 B12480.138;37402 B12480.140;39286 B12480.112;39637 B12480.91;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;42090 B12480.137;42164 B12480.98;42354 B12480.116;42419 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (28835) 4194304, degreeTerms% "10502 1;10504 -1;26634 -1;28613 -1;27990 -1;30045 -1;32666 -1;32924 -1;33476 -1;34144 -1;33162 -1;37332 -1;35778 -1;37657 -1;39205 -1;39543 -1;39957 -1;40127 -1;39177 -1;41037 -1;41160 -1;41304 -1;41225 -1;41383 -1;41943 -1;41997 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10504 B12480.69;26634 B12480.130;28613 B12480.78;27990 B12480.106;30045 B12480.135;32666 B12480.120;32924 B12480.80;33476 B12480.107;34144 B12480.81;33162 B12480.127;37332 B12480.82;35778 B12480.108;37657 B12480.136;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;39177 B12480.131;41037 B12480.94;41160 B12480.133;41304 B12480.95;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B12480.142;42090 B12480.137;42164 B12480.98;42354 B12480.116;42419 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (27997) 33554432, degreeTerms% "10502 1;10503 -1;28161 -1;28804 -1;32736 -1;32985 -1;29402 -1;30107 -1;33960 -1;34239 -1;37093 -1;37402 -1;39286 -1;39637 -1;37620 -1;37715 -1;40025 -1;40221 -1;39177 -1;41037 -1;41160 -1;41304 -1;41225 -1;41383 -1;41943 -1;41997 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10503 B12480.69;28161 B12480.132;28804 B12480.86;32736 B12480.110;32985 B12480.87;29402 B12480.122;30107 B12480.88;33960 B12480.111;34239 B12480.89;37093 B12480.138;37402 B12480.140;39286 B12480.112;39637 B12480.91;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;39177 B12480.131;41037 B12480.94;41160 B12480.133;41304 B12480.95;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B12480.142;42090 B12480.137;42164 B12480.98;42354 B12480.116;42419 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2582621) 67108864, degreeTerms% "10509 1;10515 -1;18752 -1;20516 -1;20566 -1;21316 -1;27345 -1;29432 -1;29512 -1;31946 -1;28614 -1;30054 -1;32925 -1;34145 -1;37334 -1;37670 -1;39544 -1;40128 -1;28802 -1;32984 -1;30106 -1;34238 -1;37404 -1;39638 -1;37716 -1;40222 -1;41036 -1;41305 -1;41382 -1;41998 -1;42165 -1;42420 -1;42534 -1;42754 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10515 B12480.69;18752 B12480.70;20516 B12480.71;20566 B12480.72;21316 B12480.73;27345 B12480.139;29432 B12480.75;29512 B12480.76;31946 B12480.77;28614 B12480.78;30054 B12480.79;32925 B12480.80;34145 B12480.81;37334 B12480.82;37670 B12480.83;39544 B12480.84;40128 B12480.85;28802 B12480.86;32984 B12480.87;30106 B12480.88;34238 B12480.89;37404 B12480.140;39638 B12480.91;37716 B12480.92;40222 B12480.93;41036 B12480.94;41305 B12480.95;41382 B12480.141;41998 B12480.142;42165 B12480.98;42420 B12480.99;42534 B12480.100;42754 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-122505) 16777216, degreeTerms% "10509 1;10514 -1;19172 -1;20516 -1;21152 -1;21316 -1;27907 -1;29432 -1;31787 -1;31946 -1;28005 -1;30054 -1;33484 -1;34145 -1;35793 -1;37670 -1;39958 -1;40128 -1;32734 -1;32984 -1;33959 -1;34238 -1;39287 -1;39638 -1;40026 -1;40222 -1;41161 -1;41305 -1;41944 -1;41998 -1;42355 -1;42420 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10514 B12480.69;19172 B12480.102;20516 B12480.71;21152 B12480.143;21316 B12480.73;27907 B12480.104;29432 B12480.75;31787 B12480.105;31946 B12480.77;28005 B12480.106;30054 B12480.79;33484 B12480.107;34145 B12480.81;35793 B12480.108;37670 B12480.83;39958 B12480.109;40128 B12480.85;32734 B12480.110;32984 B12480.87;33959 B12480.111;34238 B12480.89;39287 B12480.112;39638 B12480.91;40026 B12480.113;40222 B12480.93;41161 B12480.133;41305 B12480.95;41944 B12480.134;41998 B12480.142;42355 B12480.116;42420 B12480.99;42634 B12480.117;42754 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-369603) 16777216, degreeTerms% "10509 1;10513 -1;19649 -1;20566 -1;21152 -1;21316 -1;29021 -1;29512 -1;31787 -1;31946 -1;32667 -1;32925 -1;33484 -1;34145 -1;39206 -1;39544 -1;39958 -1;40128 -1;29400 -1;30106 -1;33959 -1;34238 -1;37621 -1;37716 -1;40026 -1;40222 -1;41224 -1;41382 -1;41944 -1;41998 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10513 B12480.69;19649 B12480.118;20566 B12480.72;21152 B12480.143;21316 B12480.73;29021 B12480.119;29512 B12480.76;31787 B12480.105;31946 B12480.77;32667 B12480.120;32925 B12480.80;33484 B12480.107;34145 B12480.81;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;29400 B12480.122;30106 B12480.88;33959 B12480.111;34238 B12480.89;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B12480.142;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-132891) 8388608, degreeTerms% "10509 1;10512 -1;25791 -1;27345 -1;27907 -1;29432 -1;29021 -1;29512 -1;31787 -1;31946 -1;33179 -1;37334 -1;35793 -1;37670 -1;39206 -1;39544 -1;39958 -1;40128 -1;37095 -1;37404 -1;39287 -1;39638 -1;37621 -1;37716 -1;40026 -1;40222 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10512 B12480.69;25791 B12480.126;27345 B12480.139;27907 B12480.104;29432 B12480.75;29021 B12480.119;29512 B12480.76;31787 B12480.105;31946 B12480.77;33179 B12480.127;37334 B12480.82;35793 B12480.108;37670 B12480.83;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;37095 B12480.138;37404 B12480.140;39287 B12480.112;39638 B12480.91;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3286137) 67108864, degreeTerms% "10509 1;10511 -1;26643 -1;28614 -1;28005 -1;30054 -1;32667 -1;32925 -1;33484 -1;34145 -1;33179 -1;37334 -1;35793 -1;37670 -1;39206 -1;39544 -1;39958 -1;40128 -1;39159 -1;41036 -1;41161 -1;41305 -1;41224 -1;41382 -1;41944 -1;41998 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10511 B12480.69;26643 B12480.130;28614 B12480.78;28005 B12480.106;30054 B12480.79;32667 B12480.120;32925 B12480.80;33484 B12480.107;34145 B12480.81;33179 B12480.127;37334 B12480.82;35793 B12480.108;37670 B12480.83;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;39159 B12480.131;41036 B12480.94;41161 B12480.133;41305 B12480.95;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B12480.142;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3044673) 67108864, degreeTerms% "10509 1;10510 -1;28159 -1;28802 -1;32734 -1;32984 -1;29400 -1;30106 -1;33959 -1;34238 -1;37095 -1;37404 -1;39287 -1;39638 -1;37621 -1;37716 -1;40026 -1;40222 -1;39159 -1;41036 -1;41161 -1;41305 -1;41224 -1;41382 -1;41944 -1;41998 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10510 B12480.69;28159 B12480.132;28802 B12480.86;32734 B12480.110;32984 B12480.87;29400 B12480.122;30106 B12480.88;33959 B12480.111;34238 B12480.89;37095 B12480.138;37404 B12480.140;39287 B12480.112;39638 B12480.91;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;39159 B12480.131;41036 B12480.94;41161 B12480.133;41305 B12480.95;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B12480.142;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1056193) 33554432, degreeTerms% "10516 1;10522 -1;18753 -1;20517 -1;20563 -1;21317 -1;27342 -1;29433 -1;29508 -1;31947 -1;28617 -1;30056 -1;32927 -1;34148 -1;37335 -1;37673 -1;39546 -1;40132 -1;28800 -1;32982 -1;30104 -1;34235 -1;37399 -1;39634 -1;37713 -1;40218 -1;41039 -1;41309 -1;41378 -1;41999 -1;42166 -1;42421 -1;42531 -1;42755 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10522 B12480.69;18753 B12480.70;20517 B12480.71;20563 B12480.72;21317 B12480.73;27342 B12480.139;29433 B12480.75;29508 B12480.76;31947 B12480.77;28617 B12480.78;30056 B12480.79;32927 B12480.80;34148 B12480.81;37335 B12480.82;37673 B12480.83;39546 B12480.84;40132 B12480.85;28800 B12480.86;32982 B12480.87;30104 B12480.88;34235 B12480.89;37399 B12480.140;39634 B12480.91;37713 B12480.92;40218 B12480.93;41039 B12480.94;41309 B12480.95;41378 B12480.141;41999 B12480.142;42166 B12480.98;42421 B12480.99;42531 B12480.100;42755 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-266315) 4194304, degreeTerms% "10516 1;10521 -1;19186 -1;20517 -1;21158 -1;21317 -1;27916 -1;29433 -1;31788 -1;31947 -1;28020 -1;30056 -1;33501 -1;34148 -1;35808 -1;37673 -1;39960 -1;40132 -1;32732 -1;32982 -1;33956 -1;34235 -1;39283 -1;39634 -1;40022 -1;40218 -1;41165 -1;41309 -1;41949 -1;41999 -1;42356 -1;42421 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10521 B12480.69;19186 B12480.102;20517 B12480.71;21158 B12480.103;21317 B12480.73;27916 B12480.104;29433 B12480.75;31788 B12480.105;31947 B12480.77;28020 B12480.106;30056 B12480.79;33501 B12480.107;34148 B12480.81;35808 B12480.108;37673 B12480.83;39960 B12480.109;40132 B12480.85;32732 B12480.110;32982 B12480.87;33956 B12480.111;34235 B12480.89;39283 B12480.112;39634 B12480.91;40022 B12480.113;40218 B12480.93;41165 B12480.133;41309 B12480.95;41949 B12480.134;41999 B12480.142;42356 B12480.116;42421 B12480.99;42635 B12480.117;42755 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-104205) 4194304, degreeTerms% "10516 1;10520 -1;19619 -1;20563 -1;21158 -1;21317 -1;29007 -1;29508 -1;31788 -1;31947 -1;32670 -1;32927 -1;33501 -1;34148 -1;39208 -1;39546 -1;39960 -1;40132 -1;29363 -1;30104 -1;33956 -1;34235 -1;37606 -1;37713 -1;40022 -1;40218 -1;41223 -1;41378 -1;41949 -1;41999 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10520 B12480.69;19619 B12480.118;20563 B12480.72;21158 B12480.103;21317 B12480.73;29007 B12480.145;29508 B12480.76;31788 B12480.105;31947 B12480.77;32670 B12480.120;32927 B12480.80;33501 B12480.107;34148 B12480.81;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;29363 B12480.122;30104 B12480.88;33956 B12480.111;34235 B12480.89;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B12480.142;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-221771) 33554432, degreeTerms% "10516 1;10519 -1;25785 -1;27342 -1;27916 -1;29433 -1;29007 -1;29508 -1;31788 -1;31947 -1;33173 -1;37335 -1;35808 -1;37673 -1;39208 -1;39546 -1;39960 -1;40132 -1;37092 -1;37399 -1;39283 -1;39634 -1;37606 -1;37713 -1;40022 -1;40218 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10519 B12480.69;25785 B12480.126;27342 B12480.139;27916 B12480.104;29433 B12480.75;29007 B12480.145;29508 B12480.76;31788 B12480.105;31947 B12480.77;33173 B12480.127;37335 B12480.82;35808 B12480.108;37673 B12480.83;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;37092 B12480.138;37399 B12480.140;39283 B12480.112;39634 B12480.91;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-420231) 33554432, degreeTerms% "10516 1;10518 -1;26648 -1;28617 -1;28020 -1;30056 -1;32670 -1;32927 -1;33501 -1;34148 -1;33173 -1;37335 -1;35808 -1;37673 -1;39208 -1;39546 -1;39960 -1;40132 -1;39187 -1;41039 -1;41165 -1;41309 -1;41223 -1;41378 -1;41949 -1;41999 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10518 B12480.69;26648 B12480.130;28617 B12480.78;28020 B12480.106;30056 B12480.79;32670 B12480.120;32927 B12480.80;33501 B12480.107;34148 B12480.81;33173 B12480.127;37335 B12480.82;35808 B12480.108;37673 B12480.83;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;39187 B12480.131;41039 B12480.94;41165 B12480.133;41309 B12480.95;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B12480.142;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-182007) 8388608, degreeTerms% "10516 1;10517 -1;28157 -1;28800 -1;32732 -1;32982 -1;29363 -1;30104 -1;33956 -1;34235 -1;37092 -1;37399 -1;39283 -1;39634 -1;37606 -1;37713 -1;40022 -1;40218 -1;39187 -1;41039 -1;41165 -1;41309 -1;41223 -1;41378 -1;41949 -1;41999 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10517 B12480.69;28157 B12480.132;28800 B12480.86;32732 B12480.110;32982 B12480.87;29363 B12480.122;30104 B12480.88;33956 B12480.111;34235 B12480.89;37092 B12480.138;37399 B12480.140;39283 B12480.112;39634 B12480.91;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;39187 B12480.131;41039 B12480.94;41165 B12480.133;41309 B12480.95;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B12480.142;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-266727) 4194304, degreeTerms% "10523 1;10529 -1;18754 -1;20518 -1;20564 -1;21319 -1;27346 -1;29434 -1;29510 -1;31949 -1;28615 -1;30055 -1;32926 -1;34147 -1;37337 -1;37674 -1;39547 -1;40133 -1;28801 -1;32983 -1;30105 -1;34236 -1;37401 -1;39635 -1;37714 -1;40219 -1;41038 -1;41308 -1;41379 -1;42000 -1;42167 -1;42422 -1;42532 -1;42756 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10529 B12480.69;18754 B12480.70;20518 B12480.71;20564 B12480.72;21319 B12480.73;27346 B12480.139;29434 B12480.75;29510 B12480.76;31949 B12480.77;28615 B12480.78;30055 B12480.79;32926 B12480.80;34147 B12480.81;37337 B12480.82;37674 B12480.83;39547 B12480.84;40133 B12480.85;28801 B12480.86;32983 B12480.87;30105 B12480.88;34236 B12480.89;37401 B12480.140;39635 B12480.91;37714 B12480.92;40219 B12480.93;41038 B12480.94;41308 B12480.95;41379 B12480.141;42000 B12480.142;42167 B12480.98;42422 B12480.99;42532 B12480.100;42756 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4772135) 67108864, degreeTerms% "10523 1;10528 -1;19187 -1;20518 -1;21159 -1;21319 -1;27918 -1;29434 -1;31790 -1;31949 -1;28018 -1;30055 -1;33499 -1;34147 -1;35810 -1;37674 -1;39961 -1;40133 -1;32733 -1;32983 -1;33957 -1;34236 -1;39284 -1;39635 -1;40023 -1;40219 -1;41164 -1;41308 -1;41948 -1;42000 -1;42357 -1;42422 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10528 B12480.69;19187 B12480.102;20518 B12480.71;21159 B12480.103;21319 B12480.73;27918 B12480.104;29434 B12480.75;31790 B12480.105;31949 B12480.77;28018 B12480.106;30055 B12480.79;33499 B12480.107;34147 B12480.81;35810 B12480.108;37674 B12480.83;39961 B12480.109;40133 B12480.85;32733 B12480.110;32983 B12480.87;33957 B12480.111;34236 B12480.89;39284 B12480.112;39635 B12480.91;40023 B12480.113;40219 B12480.93;41164 B12480.133;41308 B12480.95;41948 B12480.134;42000 B12480.142;42357 B12480.116;42422 B12480.99;42636 B12480.117;42756 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3693061) 67108864, degreeTerms% "10523 1;10527 -1;19627 -1;20564 -1;21159 -1;21319 -1;29019 -1;29510 -1;31790 -1;31949 -1;32668 -1;32926 -1;33499 -1;34147 -1;39209 -1;39547 -1;39961 -1;40133 -1;29380 -1;30105 -1;33957 -1;34236 -1;37619 -1;37714 -1;40023 -1;40219 -1;41222 -1;41379 -1;41948 -1;42000 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10527 B12480.69;19627 B12480.118;20564 B12480.72;21159 B12480.103;21319 B12480.73;29019 B12480.119;29510 B12480.76;31790 B12480.105;31949 B12480.77;32668 B12480.120;32926 B12480.80;33499 B12480.107;34147 B12480.81;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;29380 B12480.122;30105 B12480.88;33957 B12480.111;34236 B12480.89;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B12480.142;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (280919) 67108864, degreeTerms% "10523 1;10526 -1;25792 -1;27346 -1;27918 -1;29434 -1;29019 -1;29510 -1;31790 -1;31949 -1;33176 -1;37337 -1;35810 -1;37674 -1;39209 -1;39547 -1;39961 -1;40133 -1;37096 -1;37401 -1;39284 -1;39635 -1;37619 -1;37714 -1;40023 -1;40219 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10526 B12480.69;25792 B12480.126;27346 B12480.139;27918 B12480.104;29434 B12480.75;29019 B12480.119;29510 B12480.76;31790 B12480.105;31949 B12480.77;33176 B12480.127;37337 B12480.82;35810 B12480.108;37674 B12480.83;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;37096 B12480.128;37401 B12480.140;39284 B12480.112;39635 B12480.91;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1189575) 67108864, degreeTerms% "10523 1;10525 -1;26613 -1;28615 -1;28018 -1;30055 -1;32668 -1;32926 -1;33499 -1;34147 -1;33176 -1;37337 -1;35810 -1;37674 -1;39209 -1;39547 -1;39961 -1;40133 -1;39142 -1;41038 -1;41164 -1;41308 -1;41222 -1;41379 -1;41948 -1;42000 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10525 B12480.69;26613 B12480.130;28615 B12480.78;28018 B12480.106;30055 B12480.79;32668 B12480.120;32926 B12480.80;33499 B12480.107;34147 B12480.81;33176 B12480.127;37337 B12480.82;35810 B12480.108;37674 B12480.83;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;39142 B12480.131;41038 B12480.94;41164 B12480.133;41308 B12480.95;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B12480.142;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1730797) 67108864, degreeTerms% "10523 1;10524 -1;28158 -1;28801 -1;32733 -1;32983 -1;29380 -1;30105 -1;33957 -1;34236 -1;37096 -1;37401 -1;39284 -1;39635 -1;37619 -1;37714 -1;40023 -1;40219 -1;39142 -1;41038 -1;41164 -1;41308 -1;41222 -1;41379 -1;41948 -1;42000 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10524 B12480.69;28158 B12480.132;28801 B12480.86;32733 B12480.110;32983 B12480.87;29380 B12480.122;30105 B12480.88;33957 B12480.111;34236 B12480.89;37096 B12480.128;37401 B12480.140;39284 B12480.112;39635 B12480.91;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;39142 B12480.131;41038 B12480.94;41164 B12480.133;41308 B12480.95;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B12480.142;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1042947) 33554432, degreeTerms% "10530 1;10536 -1;18755 -1;20519 -1;20574 -1;21320 -1;27347 -1;29446 -1;29533 -1;31951 -1;28599 -1;30031 -1;32910 -1;34129 -1;37339 -1;37675 -1;39550 -1;40134 -1;28813 -1;32987 -1;30109 -1;34241 -1;37416 -1;39651 -1;37724 -1;40231 -1;41015 -1;41289 -1;41374 -1;41989 -1;42168 -1;42423 -1;42544 -1;42757 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10536 B12480.69;18755 B12480.70;20519 B12480.71;20574 B12480.72;21320 B12480.73;27347 B12480.74;29446 B12480.75;29533 B12480.76;31951 B12480.77;28599 B12480.78;30031 B12480.79;32910 B12480.80;34129 B12480.81;37339 B12480.82;37675 B12480.83;39550 B12480.84;40134 B12480.85;28813 B12480.86;32987 B12480.87;30109 B12480.88;34241 B12480.89;37416 B12480.90;39651 B12480.91;37724 B12480.92;40231 B12480.93;41015 B12480.94;41289 B12480.95;41374 B12480.96;41989 B12480.97;42168 B12480.98;42423 B12480.99;42544 B12480.100;42757 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2019063) 67108864, degreeTerms% "10530 1;10535 -1;19188 -1;20519 -1;21161 -1;21320 -1;27919 -1;29446 -1;31792 -1;31951 -1;28010 -1;30031 -1;33490 -1;34129 -1;35818 -1;37675 -1;39962 -1;40134 -1;32738 -1;32987 -1;33962 -1;34241 -1;39300 -1;39651 -1;40040 -1;40231 -1;41150 -1;41289 -1;41932 -1;41989 -1;42358 -1;42423 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10535 B12480.69;19188 B12480.102;20519 B12480.71;21161 B12480.103;21320 B12480.73;27919 B12480.104;29446 B12480.75;31792 B12480.105;31951 B12480.77;28010 B12480.106;30031 B12480.79;33490 B12480.107;34129 B12480.81;35818 B12480.108;37675 B12480.83;39962 B12480.109;40134 B12480.85;32738 B12480.110;32987 B12480.87;33962 B12480.111;34241 B12480.89;39300 B12480.112;39651 B12480.91;40040 B12480.113;40231 B12480.93;41150 B12480.114;41289 B12480.95;41932 B12480.115;41989 B12480.97;42358 B12480.116;42423 B12480.99;42637 B12480.117;42757 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-174525) 16777216, degreeTerms% "10530 1;10534 -1;19654 -1;20574 -1;21161 -1;21320 -1;29030 -1;29533 -1;31792 -1;31951 -1;32653 -1;32910 -1;33490 -1;34129 -1;39212 -1;39550 -1;39962 -1;40134 -1;29403 -1;30109 -1;33962 -1;34241 -1;37632 -1;37724 -1;40040 -1;40231 -1;41209 -1;41374 -1;41932 -1;41989 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10534 B12480.69;19654 B12480.118;20574 B12480.72;21161 B12480.103;21320 B12480.73;29030 B12480.119;29533 B12480.76;31792 B12480.105;31951 B12480.77;32653 B12480.120;32910 B12480.80;33490 B12480.107;34129 B12480.81;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;29403 B12480.122;30109 B12480.88;33962 B12480.111;34241 B12480.89;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B12480.97;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1259937) 33554432, degreeTerms% "10530 1;10533 -1;25823 -1;27347 -1;27919 -1;29446 -1;29030 -1;29533 -1;31792 -1;31951 -1;33199 -1;37339 -1;35818 -1;37675 -1;39212 -1;39550 -1;39962 -1;40134 -1;37115 -1;37416 -1;39300 -1;39651 -1;37632 -1;37724 -1;40040 -1;40231 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10533 B12480.69;25823 B12480.126;27347 B12480.74;27919 B12480.104;29446 B12480.75;29030 B12480.119;29533 B12480.76;31792 B12480.105;31951 B12480.77;33199 B12480.127;37339 B12480.82;35818 B12480.108;37675 B12480.83;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;37115 B12480.128;37416 B12480.90;39300 B12480.112;39651 B12480.91;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B12480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-653625) 33554432, degreeTerms% "10530 1;10532 -1;26597 -1;28599 -1;28010 -1;30031 -1;32653 -1;32910 -1;33490 -1;34129 -1;33199 -1;37339 -1;35818 -1;37675 -1;39212 -1;39550 -1;39962 -1;40134 -1;39123 -1;41015 -1;41150 -1;41289 -1;41209 -1;41374 -1;41932 -1;41989 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10532 B12480.69;26597 B12480.130;28599 B12480.78;28010 B12480.106;30031 B12480.79;32653 B12480.120;32910 B12480.80;33490 B12480.107;34129 B12480.81;33199 B12480.127;37339 B12480.82;35818 B12480.108;37675 B12480.83;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;39123 B12480.131;41015 B12480.94;41150 B12480.114;41289 B12480.95;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B12480.97;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B12480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72675) 8388608, degreeTerms% "10530 1;10531 -1;28162 -1;28813 -1;32738 -1;32987 -1;29403 -1;30109 -1;33962 -1;34241 -1;37115 -1;37416 -1;39300 -1;39651 -1;37632 -1;37724 -1;40040 -1;40231 -1;39123 -1;41015 -1;41150 -1;41289 -1;41209 -1;41374 -1;41932 -1;41989 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10531 B12480.69;28162 B12480.132;28813 B12480.86;32738 B12480.110;32987 B12480.87;29403 B12480.122;30109 B12480.88;33962 B12480.111;34241 B12480.89;37115 B12480.128;37416 B12480.90;39300 B12480.112;39651 B12480.91;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;39123 B12480.131;41015 B12480.94;41150 B12480.114;41289 B12480.95;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B12480.97;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B12480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (256635) 16777216, degreeTerms% "10537 1;10543 -1;18756 -1;20520 -1;20568 -1;21321 -1;27348 -1;29447 -1;29525 -1;31952 -1;28602 -1;30034 -1;32913 -1;34131 -1;37341 -1;37676 -1;39551 -1;40135 -1;28779 -1;32971 -1;30082 -1;34222 -1;37408 -1;39642 -1;37718 -1;40224 -1;41016 -1;41291 -1;41369 -1;41991 -1;42169 -1;42424 -1;42536 -1;42758 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10543 B12480.69;18756 B12480.70;20520 B12480.71;20568 B12480.72;21321 B12480.73;27348 B12480.139;29447 B12480.75;29525 B12480.76;31952 B12480.77;28602 B12480.78;30034 B12480.79;32913 B12480.80;34131 B12480.81;37341 B12480.82;37676 B12480.83;39551 B12480.84;40135 B12480.85;28779 B12480.86;32971 B12480.87;30082 B12480.88;34222 B12480.89;37408 B12480.140;39642 B12480.91;37718 B12480.92;40224 B12480.93;41016 B12480.94;41291 B12480.95;41369 B12480.96;41991 B12480.97;42169 B12480.98;42424 B12480.99;42536 B12480.100;42758 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-73655) 16777216, degreeTerms% "10537 1;10542 -1;19189 -1;20520 -1;21162 -1;21321 -1;27920 -1;29447 -1;31793 -1;31952 -1;28012 -1;30034 -1;33492 -1;34131 -1;35820 -1;37676 -1;39963 -1;40135 -1;32721 -1;32971 -1;33946 -1;34222 -1;39291 -1;39642 -1;40030 -1;40224 -1;41151 -1;41291 -1;41933 -1;41991 -1;42359 -1;42424 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10542 B12480.69;19189 B12480.102;20520 B12480.71;21162 B12480.103;21321 B12480.73;27920 B12480.104;29447 B12480.75;31793 B12480.105;31952 B12480.77;28012 B12480.106;30034 B12480.79;33492 B12480.107;34131 B12480.81;35820 B12480.108;37676 B12480.83;39963 B12480.109;40135 B12480.85;32721 B12480.110;32971 B12480.87;33946 B12480.111;34222 B12480.89;39291 B12480.112;39642 B12480.91;40030 B12480.113;40224 B12480.93;41151 B12480.114;41291 B12480.95;41933 B12480.115;41991 B12480.97;42359 B12480.116;42424 B12480.99;42638 B12480.117;42758 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-899951) 67108864, degreeTerms% "10537 1;10541 -1;19651 -1;20568 -1;21162 -1;21321 -1;29024 -1;29525 -1;31793 -1;31952 -1;32655 -1;32913 -1;33492 -1;34131 -1;39213 -1;39551 -1;39963 -1;40135 -1;29388 -1;30082 -1;33946 -1;34222 -1;37625 -1;37718 -1;40030 -1;40224 -1;41199 -1;41369 -1;41933 -1;41991 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10541 B12480.69;19651 B12480.118;20568 B12480.72;21162 B12480.103;21321 B12480.73;29024 B12480.119;29525 B12480.76;31793 B12480.105;31952 B12480.77;32655 B12480.120;32913 B12480.80;33492 B12480.107;34131 B12480.81;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;29388 B12480.122;30082 B12480.88;33946 B12480.111;34222 B12480.89;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B12480.97;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1187683) 67108864, degreeTerms% "10537 1;10540 -1;25824 -1;27348 -1;27920 -1;29447 -1;29024 -1;29525 -1;31793 -1;31952 -1;33205 -1;37341 -1;35820 -1;37676 -1;39213 -1;39551 -1;39963 -1;40135 -1;37099 -1;37408 -1;39291 -1;39642 -1;37625 -1;37718 -1;40030 -1;40224 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10540 B12480.69;25824 B12480.126;27348 B12480.139;27920 B12480.104;29447 B12480.75;29024 B12480.119;29525 B12480.76;31793 B12480.105;31952 B12480.77;33205 B12480.127;37341 B12480.82;35820 B12480.108;37676 B12480.83;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;37099 B12480.128;37408 B12480.140;39291 B12480.112;39642 B12480.91;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-264673) 16777216, degreeTerms% "10537 1;10539 -1;26605 -1;28602 -1;28012 -1;30034 -1;32655 -1;32913 -1;33492 -1;34131 -1;33205 -1;37341 -1;35820 -1;37676 -1;39213 -1;39551 -1;39963 -1;40135 -1;39127 -1;41016 -1;41151 -1;41291 -1;41199 -1;41369 -1;41933 -1;41991 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10539 B12480.69;26605 B12480.130;28602 B12480.78;28012 B12480.106;30034 B12480.79;32655 B12480.120;32913 B12480.80;33492 B12480.107;34131 B12480.81;33205 B12480.127;37341 B12480.82;35820 B12480.108;37676 B12480.83;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;39127 B12480.131;41016 B12480.94;41151 B12480.114;41291 B12480.95;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B12480.97;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2864883) 67108864, degreeTerms% "10537 1;10538 -1;28138 -1;28779 -1;32721 -1;32971 -1;29388 -1;30082 -1;33946 -1;34222 -1;37099 -1;37408 -1;39291 -1;39642 -1;37625 -1;37718 -1;40030 -1;40224 -1;39127 -1;41016 -1;41151 -1;41291 -1;41199 -1;41369 -1;41933 -1;41991 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10538 B12480.69;28138 B12480.132;28779 B12480.86;32721 B12480.110;32971 B12480.87;29388 B12480.122;30082 B12480.88;33946 B12480.111;34222 B12480.89;37099 B12480.128;37408 B12480.140;39291 B12480.112;39642 B12480.91;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;39127 B12480.131;41016 B12480.94;41151 B12480.114;41291 B12480.95;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B12480.97;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (150007) 67108864, degreeTerms% "10544 1;10550 -1;18758 -1;20521 -1;20576 -1;21322 -1;27350 -1;29448 -1;29534 -1;31953 -1;28603 -1;30035 -1;32914 -1;34132 -1;37343 -1;37677 -1;39552 -1;40137 -1;28814 -1;32988 -1;30110 -1;34242 -1;37417 -1;39652 -1;37725 -1;40232 -1;41018 -1;41293 -1;41376 -1;41993 -1;42173 -1;42427 -1;42546 -1;42759 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10550 B12480.69;18758 B12480.70;20521 B12480.71;20576 B12480.72;21322 B12480.73;27350 B12480.74;29448 B12480.75;29534 B12480.76;31953 B12480.77;28603 B12480.78;30035 B12480.79;32914 B12480.80;34132 B12480.81;37343 B12480.82;37677 B12480.83;39552 B12480.84;40137 B12480.85;28814 B12480.86;32988 B12480.87;30110 B12480.88;34242 B12480.89;37417 B12480.90;39652 B12480.91;37725 B12480.92;40232 B12480.93;41018 B12480.94;41293 B12480.95;41376 B12480.96;41993 B12480.97;42173 B12480.98;42427 B12480.99;42546 B12480.100;42759 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-902173) 33554432, degreeTerms% "10544 1;10549 -1;19158 -1;20521 -1;21140 -1;21322 -1;27893 -1;29448 -1;31794 -1;31953 -1;27980 -1;30035 -1;33456 -1;34132 -1;35803 -1;37677 -1;39964 -1;40137 -1;32739 -1;32988 -1;33939 -1;34242 -1;39301 -1;39652 -1;40041 -1;40232 -1;41152 -1;41293 -1;41934 -1;41993 -1;42362 -1;42427 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10549 B12480.69;19158 B12480.102;20521 B12480.71;21140 B12480.143;21322 B12480.73;27893 B12480.104;29448 B12480.75;31794 B12480.105;31953 B12480.77;27980 B12480.106;30035 B12480.79;33456 B12480.107;34132 B12480.81;35803 B12480.108;37677 B12480.83;39964 B12480.109;40137 B12480.85;32739 B12480.110;32988 B12480.87;33939 B12480.144;34242 B12480.89;39301 B12480.112;39652 B12480.91;40041 B12480.113;40232 B12480.93;41152 B12480.114;41293 B12480.95;41934 B12480.115;41993 B12480.97;42362 B12480.116;42427 B12480.99;42639 B12480.117;42759 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (157453) 67108864, degreeTerms% "10544 1;10548 -1;19612 -1;20576 -1;21140 -1;21322 -1;29019 -1;29534 -1;31794 -1;31953 -1;32656 -1;32914 -1;33456 -1;34132 -1;39214 -1;39552 -1;39964 -1;40137 -1;29354 -1;30110 -1;33939 -1;34242 -1;37619 -1;37725 -1;40041 -1;40232 -1;41211 -1;41376 -1;41934 -1;41993 -1;42489 -1;42546 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10548 B12480.69;19612 B12480.118;20576 B12480.72;21140 B12480.143;21322 B12480.73;29019 B12480.145;29534 B12480.76;31794 B12480.105;31953 B12480.77;32656 B12480.120;32914 B12480.80;33456 B12480.107;34132 B12480.81;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;29354 B12480.122;30110 B12480.88;33939 B12480.144;34242 B12480.89;37619 B12480.146;37725 B12480.92;40041 B12480.113;40232 B12480.93;41211 B12480.124;41376 B12480.96;41934 B12480.115;41993 B12480.97;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12592
end

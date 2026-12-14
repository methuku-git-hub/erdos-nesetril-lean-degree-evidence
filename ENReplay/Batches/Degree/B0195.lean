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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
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
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2110615) 33554432, degreeTerms% "10399 1;10404 -1;19115 -1;20495 -1;21115 -1;21298 -1;27840 -1;29403 -1;31765 -1;31925 -1;27944 -1;30015 -1;33404 -1;34089 -1;35692 -1;37632 -1;39930 -1;40074 -1;32632 -1;32893 -1;33430 -1;34098 -1;39183 -1;39508 -1;39941 -1;40094 -1;41135 -1;41249 -1;41919 -1;41973 -1;42130 -1;42217 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10404 B12480.0;19115 B12480.1;20495 B12480.2;21115 B12480.3;21298 B12480.4;27840 B12480.5;29403 B12480.6;31765 B12480.7;31925 B12480.8;27944 B12480.9;30015 B12480.10;33404 B12480.11;34089 B12480.12;35692 B12480.13;37632 B12480.14;39930 B12480.15;40074 B12480.16;32632 B12480.17;32893 B12480.18;33430 B12480.19;34098 B12480.20;39183 B12480.21;39508 B12480.22;39941 B12480.23;40094 B12480.24;41135 B12480.25;41249 B12480.26;41919 B12480.27;41973 B12480.28;42130 B12480.29;42217 B12480.30;42272 B12480.31;42332 B12480.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-985507) 33554432, degreeTerms% "10399 1;10403 -1;19142 -1;20501 -1;21115 -1;21298 -1;27867 -1;29410 -1;31765 -1;31925 -1;32627 -1;32889 -1;33404 -1;34089 -1;39168 -1;39493 -1;39930 -1;40074 -1;27956 -1;30020 -1;33430 -1;34098 -1;35722 -1;37644 -1;39941 -1;40094 -1;41125 -1;41261 -1;41919 -1;41973 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10403 B12480.0;19142 B12480.33;20501 B12480.34;21115 B12480.3;21298 B12480.4;27867 B12480.35;29410 B12480.36;31765 B12480.7;31925 B12480.8;32627 B12480.37;32889 B12480.38;33404 B12480.11;34089 B12480.12;39168 B12480.39;39493 B12480.40;39930 B12480.15;40074 B12480.16;27956 B12480.41;30020 B12480.42;33430 B12480.19;34098 B12480.20;35722 B12480.43;37644 B12480.44;39941 B12480.23;40094 B12480.24;41125 B12480.45;41261 B12480.46;41919 B12480.27;41973 B12480.28;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (970785) 16777216, degreeTerms% "10399 1;10402 -1;25666 -1;27334 -1;27840 -1;29403 -1;27867 -1;29410 -1;31765 -1;31925 -1;29748 -1;37301 -1;35692 -1;37632 -1;39168 -1;39493 -1;39930 -1;40074 -1;29739 -1;37313 -1;39183 -1;39508 -1;35722 -1;37644 -1;39941 -1;40094 -1;36154 -1;42087 -1;42130 -1;42217 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10402 B12480.0;25666 B12480.49;27334 B12480.50;27840 B12480.5;29403 B12480.6;27867 B12480.35;29410 B12480.36;31765 B12480.7;31925 B12480.8;29748 B12480.51;37301 B12480.52;35692 B12480.13;37632 B12480.14;39168 B12480.39;39493 B12480.40;39930 B12480.15;40074 B12480.16;29739 B12480.53;37313 B12480.54;39183 B12480.21;39508 B12480.22;35722 B12480.43;37644 B12480.44;39941 B12480.23;40094 B12480.24;36154 B12480.55;42087 B12480.56;42130 B12480.29;42217 B12480.30;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3590351) 67108864, degreeTerms% "10399 1;10401 -1;26091 -1;28578 -1;27944 -1;30015 -1;32627 -1;32889 -1;33404 -1;34089 -1;29748 -1;37301 -1;35692 -1;37632 -1;39168 -1;39493 -1;39930 -1;40074 -1;33305 -1;40980 -1;41135 -1;41249 -1;41125 -1;41261 -1;41919 -1;41973 -1;36154 -1;42087 -1;42130 -1;42217 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10401 B12480.0;26091 B12480.57;28578 B12480.58;27944 B12480.9;30015 B12480.10;32627 B12480.37;32889 B12480.38;33404 B12480.11;34089 B12480.12;29748 B12480.51;37301 B12480.52;35692 B12480.13;37632 B12480.14;39168 B12480.39;39493 B12480.40;39930 B12480.15;40074 B12480.16;33305 B12480.59;40980 B12480.60;41135 B12480.25;41249 B12480.26;41125 B12480.45;41261 B12480.46;41919 B12480.27;41973 B12480.28;36154 B12480.55;42087 B12480.56;42130 B12480.29;42217 B12480.30;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (327151) 16777216, degreeTerms% "10399 1;10400 -1;26070 -1;28582 -1;32632 -1;32893 -1;27956 -1;30020 -1;33430 -1;34098 -1;29739 -1;37313 -1;39183 -1;39508 -1;35722 -1;37644 -1;39941 -1;40094 -1;33305 -1;40980 -1;41135 -1;41249 -1;41125 -1;41261 -1;41919 -1;41973 -1;36154 -1;42087 -1;42130 -1;42217 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10400 B12480.0;26070 B12480.61;28582 B12480.62;32632 B12480.17;32893 B12480.18;27956 B12480.41;30020 B12480.42;33430 B12480.19;34098 B12480.20;29739 B12480.53;37313 B12480.54;39183 B12480.21;39508 B12480.22;35722 B12480.43;37644 B12480.44;39941 B12480.23;40094 B12480.24;33305 B12480.59;40980 B12480.60;41135 B12480.25;41249 B12480.26;41125 B12480.45;41261 B12480.46;41919 B12480.27;41973 B12480.28;36154 B12480.55;42087 B12480.56;42130 B12480.29;42217 B12480.30;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-7729403) 67108864, degreeTerms% "10406 1;10410 -1;18735 -1;20498 -2;21299 -1;27335 -1;29405 -2;31926 -1;28579 -2;30017 -2;32890 -2;34091 -2;37304 -2;37637 -2;39496 -2;40079 -2;40982 -1;41252 -2;41974 -1;42088 -1;42219 -2;42333 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10410 B12480.63;18735 B12480.64;20498 B12480.2;20498 B12480.34;21299 B12480.4;27335 B12480.50;29405 B12480.6;29405 B12480.36;31926 B12480.8;28579 B12480.58;30017 B12480.10;32890 B12480.38;34091 B12480.12;37304 B12480.52;37637 B12480.14;39496 B12480.40;40079 B12480.16;28579 B12480.62;32890 B12480.18;30017 B12480.65;34091 B12480.20;37304 B12480.54;39496 B12480.22;37637 B12480.66;40079 B12480.24;40982 B12480.60;41252 B12480.26;41252 B12480.46;41974 B12480.28;42088 B12480.56;42219 B12480.30;42219 B12480.48;42333 B12480.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (824327) 67108864, degreeTerms% "10406 1;10409 -1;19121 -1;20498 -1;21117 -1;21299 -1;27846 -1;29405 -1;31766 -1;31926 -1;27947 -1;30017 -1;33408 -2;34091 -2;35697 -1;37637 -1;39933 -2;40079 -2;32628 -1;32890 -1;39171 -1;39496 -1;41127 -1;41252 -1;41921 -1;41974 -1;42127 -1;42219 -1;42273 -1;42333 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10409 B12480.63;19121 B12480.1;20498 B12480.2;21117 B12480.3;21299 B12480.4;27846 B12480.5;29405 B12480.6;31766 B12480.7;31926 B12480.8;27947 B12480.9;30017 B12480.10;33408 B12480.11;34091 B12480.12;35697 B12480.13;37637 B12480.14;39933 B12480.15;40079 B12480.16;32628 B12480.17;32890 B12480.18;33408 B12480.19;34091 B12480.20;39171 B12480.21;39496 B12480.22;39933 B12480.23;40079 B12480.24;41127 B12480.25;41252 B12480.26;41921 B12480.27;41974 B12480.28;42127 B12480.29;42219 B12480.30;42273 B12480.31;42333 B12480.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (824327) 67108864, degreeTerms% "10406 1;10409 -1;19121 -1;20498 -1;21117 -1;21299 -1;27846 -1;29405 -1;31766 -1;31926 -1;32628 -1;32890 -1;33408 -2;34091 -2;39171 -1;39496 -1;39933 -2;40079 -2;27947 -1;30017 -1;35697 -1;37637 -1;41127 -1;41252 -1;41921 -1;41974 -1;42127 -1;42219 -1;42273 -1;42333 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10409 B12480.63;19121 B12480.1;20498 B12480.2;21117 B12480.3;21299 B12480.4;27846 B12480.5;29405 B12480.6;31766 B12480.7;31926 B12480.8;27947 B12480.9;30017 B12480.10;33408 B12480.11;34091 B12480.12;35697 B12480.13;37637 B12480.14;39933 B12480.15;40079 B12480.16;32628 B12480.17;32890 B12480.18;33408 B12480.19;34091 B12480.20;39171 B12480.21;39496 B12480.22;39933 B12480.23;40079 B12480.24;41127 B12480.25;41252 B12480.26;41921 B12480.27;41974 B12480.28;42127 B12480.29;42219 B12480.30;42273 B12480.31;42333 B12480.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13873325) 67108864, degreeTerms% "10406 1;10408 -1;25667 -1;27335 -1;27846 -2;29405 -2;31766 -1;31926 -1;29741 -2;37304 -2;35697 -2;37637 -2;39171 -2;39496 -2;39933 -2;40079 -2;36156 -1;42088 -1;42127 -2;42219 -2;42273 -1;42333 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10408 B12480.63;25667 B12480.49;27335 B12480.50;27846 B12480.5;29405 B12480.6;27846 B12480.35;29405 B12480.36;31766 B12480.7;31926 B12480.8;29741 B12480.51;37304 B12480.52;35697 B12480.13;37637 B12480.14;39171 B12480.39;39496 B12480.40;39933 B12480.15;40079 B12480.16;29741 B12480.53;37304 B12480.54;39171 B12480.21;39496 B12480.22;35697 B12480.43;37637 B12480.66;39933 B12480.23;40079 B12480.24;36156 B12480.67;42088 B12480.56;42127 B12480.29;42219 B12480.30;42127 B12480.47;42219 B12480.48;42273 B12480.31;42333 B12480.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (248865) 4194304, degreeTerms% "10406 1;10407 -1;26073 -1;28579 -1;27947 -1;30017 -1;32628 -1;32890 -1;33408 -1;34091 -1;29741 -1;37304 -1;35697 -1;37637 -1;39171 -1;39496 -1;39933 -1;40079 -1;33308 -1;40982 -1;41127 -2;41252 -2;41921 -1;41974 -1;36156 -1;42088 -1;42127 -2;42219 -2;42273 -1;42333 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10407 B12480.63;26073 B12480.57;28579 B12480.58;27947 B12480.9;30017 B12480.10;32628 B12480.37;32890 B12480.38;33408 B12480.11;34091 B12480.12;29741 B12480.51;37304 B12480.52;35697 B12480.13;37637 B12480.14;39171 B12480.39;39496 B12480.40;39933 B12480.15;40079 B12480.16;33308 B12480.68;40982 B12480.60;41127 B12480.25;41252 B12480.26;41127 B12480.45;41252 B12480.46;41921 B12480.27;41974 B12480.28;36156 B12480.67;42088 B12480.56;42127 B12480.29;42219 B12480.30;42127 B12480.47;42219 B12480.48;42273 B12480.31;42333 B12480.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (248865) 4194304, degreeTerms% "10406 1;10407 -1;26073 -1;28579 -1;32628 -1;32890 -1;27947 -1;30017 -1;33408 -1;34091 -1;29741 -1;37304 -1;39171 -1;39496 -1;35697 -1;37637 -1;39933 -1;40079 -1;33308 -1;40982 -1;41127 -2;41252 -2;41921 -1;41974 -1;36156 -1;42088 -1;42127 -2;42219 -2;42273 -1;42333 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10407 B12480.63;26073 B12480.57;28579 B12480.58;27947 B12480.9;30017 B12480.10;32628 B12480.37;32890 B12480.38;33408 B12480.11;34091 B12480.12;29741 B12480.51;37304 B12480.52;35697 B12480.13;37637 B12480.14;39171 B12480.39;39496 B12480.40;39933 B12480.15;40079 B12480.16;33308 B12480.68;40982 B12480.60;41127 B12480.25;41252 B12480.26;41127 B12480.45;41252 B12480.46;41921 B12480.27;41974 B12480.28;36156 B12480.67;42088 B12480.56;42127 B12480.29;42219 B12480.30;42127 B12480.47;42219 B12480.48;42273 B12480.31;42333 B12480.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-289551) 16777216, degreeTerms% "10411 1;10417 -1;18736 -1;20502 -1;20550 -1;21300 -1;27336 -1;29413 -1;29491 -1;31929 -1;28588 -1;30024 -1;32900 -1;34104 -1;37316 -1;37645 -1;39514 -1;40095 -1;28786 -1;32958 -1;30067 -1;34195 -1;37394 -1;39605 -1;37696 -1;40200 -1;40992 -1;41264 -1;41355 -1;41975 -1;42145 -1;42399 -1;42511 -1;42740 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10417 B12480.69;18736 B12480.70;20502 B12480.71;20550 B12480.72;21300 B12480.73;27336 B12480.74;29413 B12480.75;29491 B12480.76;31929 B12480.77;28588 B12480.78;30024 B12480.79;32900 B12480.80;34104 B12480.81;37316 B12480.82;37645 B12480.83;39514 B12480.84;40095 B12480.85;28786 B12480.86;32958 B12480.87;30067 B12480.88;34195 B12480.89;37394 B12480.90;39605 B12480.91;37696 B12480.92;40200 B12480.93;40992 B12480.94;41264 B12480.95;41355 B12480.96;41975 B12480.97;42145 B12480.98;42399 B12480.99;42511 B12480.100;42740 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1830061) 67108864, degreeTerms% "10411 1;10416 -1;19143 -1;20502 -1;21131 -1;21300 -1;27868 -1;29413 -1;31769 -1;31929 -1;27965 -1;30024 -1;33440 -1;34104 -1;35783 -1;37645 -1;39943 -1;40095 -1;32708 -1;32958 -1;33932 -1;34195 -1;39267 -1;39605 -1;40004 -1;40200 -1;41143 -1;41264 -1;41924 -1;41975 -1;42334 -1;42399 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10416 B12480.69;19143 B12480.102;20502 B12480.71;21131 B12480.103;21300 B12480.73;27868 B12480.104;29413 B12480.75;31769 B12480.105;31929 B12480.77;27965 B12480.106;30024 B12480.79;33440 B12480.107;34104 B12480.81;35783 B12480.108;37645 B12480.83;39943 B12480.109;40095 B12480.85;32708 B12480.110;32958 B12480.87;33932 B12480.111;34195 B12480.89;39267 B12480.112;39605 B12480.91;40004 B12480.113;40200 B12480.93;41143 B12480.114;41264 B12480.95;41924 B12480.115;41975 B12480.97;42334 B12480.116;42399 B12480.99;42620 B12480.117;42740 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-879979) 67108864, degreeTerms% "10411 1;10415 -1;19639 -1;20550 -1;21131 -1;21300 -1;29003 -1;29491 -1;31769 -1;31929 -1;32642 -1;32900 -1;33440 -1;34104 -1;39189 -1;39514 -1;39943 -1;40095 -1;29392 -1;30067 -1;33932 -1;34195 -1;37602 -1;37696 -1;40004 -1;40200 -1;41186 -1;41355 -1;41924 -1;41975 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10415 B12480.69;19639 B12480.118;20550 B12480.72;21131 B12480.103;21300 B12480.73;29003 B12480.119;29491 B12480.76;31769 B12480.105;31929 B12480.77;32642 B12480.120;32900 B12480.80;33440 B12480.107;34104 B12480.81;39189 B12480.121;39514 B12480.84;39943 B12480.109;40095 B12480.85;29392 B12480.122;30067 B12480.88;33932 B12480.111;34195 B12480.89;37602 B12480.123;37696 B12480.92;40004 B12480.113;40200 B12480.93;41186 B12480.124;41355 B12480.96;41924 B12480.115;41975 B12480.97;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-762783) 67108864, degreeTerms% "10411 1;10414 -1;25817 -1;27336 -1;27868 -1;29413 -1;29003 -1;29491 -1;31769 -1;31929 -1;33217 -1;37316 -1;35783 -1;37645 -1;39189 -1;39514 -1;39943 -1;40095 -1;37107 -1;37394 -1;39267 -1;39605 -1;37602 -1;37696 -1;40004 -1;40200 -1;42089 -1;42145 -1;42334 -1;42399 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10414 B12480.69;25817 B12480.126;27336 B12480.74;27868 B12480.104;29413 B12480.75;29003 B12480.119;29491 B12480.76;31769 B12480.105;31929 B12480.77;33217 B12480.127;37316 B12480.82;35783 B12480.108;37645 B12480.83;39189 B12480.121;39514 B12480.84;39943 B12480.109;40095 B12480.85;37107 B12480.128;37394 B12480.90;39267 B12480.112;39605 B12480.91;37602 B12480.123;37696 B12480.92;40004 B12480.113;40200 B12480.93;42089 B12480.129;42145 B12480.98;42334 B12480.116;42399 B12480.99;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1772957) 67108864, degreeTerms% "10411 1;10413 -1;26624 -1;28588 -1;27965 -1;30024 -1;32642 -1;32900 -1;33440 -1;34104 -1;33217 -1;37316 -1;35783 -1;37645 -1;39189 -1;39514 -1;39943 -1;40095 -1;39179 -1;40992 -1;41143 -1;41264 -1;41186 -1;41355 -1;41924 -1;41975 -1;42089 -1;42145 -1;42334 -1;42399 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10413 B12480.69;26624 B12480.130;28588 B12480.78;27965 B12480.106;30024 B12480.79;32642 B12480.120;32900 B12480.80;33440 B12480.107;34104 B12480.81;33217 B12480.127;37316 B12480.82;35783 B12480.108;37645 B12480.83;39189 B12480.121;39514 B12480.84;39943 B12480.109;40095 B12480.85;39179 B12480.131;40992 B12480.94;41143 B12480.114;41264 B12480.95;41186 B12480.124;41355 B12480.96;41924 B12480.115;41975 B12480.97;42089 B12480.129;42145 B12480.98;42334 B12480.116;42399 B12480.99;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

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

end EN.Certificate.ReplayDegreeRows.Rows12480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-357655) 33554432, degreeTerms% "10411 1;10412 -1;28145 -1;28786 -1;32708 -1;32958 -1;29392 -1;30067 -1;33932 -1;34195 -1;37107 -1;37394 -1;39267 -1;39605 -1;37602 -1;37696 -1;40004 -1;40200 -1;39179 -1;40992 -1;41143 -1;41264 -1;41186 -1;41355 -1;41924 -1;41975 -1;42089 -1;42145 -1;42334 -1;42399 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10412 B12480.69;28145 B12480.132;28786 B12480.86;32708 B12480.110;32958 B12480.87;29392 B12480.122;30067 B12480.88;33932 B12480.111;34195 B12480.89;37107 B12480.128;37394 B12480.90;39267 B12480.112;39605 B12480.91;37602 B12480.123;37696 B12480.92;40004 B12480.113;40200 B12480.93;39179 B12480.131;40992 B12480.94;41143 B12480.114;41264 B12480.95;41186 B12480.124;41355 B12480.96;41924 B12480.115;41975 B12480.97;42089 B12480.129;42145 B12480.98;42334 B12480.116;42399 B12480.99;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2484153) 67108864, degreeTerms% "10418 1;10424 -1;18737 -1;20503 -1;20551 -1;21301 -1;27337 -1;29414 -1;29492 -1;31930 -1;28590 -1;30027 -1;32902 -1;34107 -1;37317 -1;37647 -1;39516 -1;40097 -1;28787 -1;32960 -1;30070 -1;34198 -1;37396 -1;39607 -1;37698 -1;40202 -1;40996 -1;41267 -1;41359 -1;41978 -1;42146 -1;42400 -1;42512 -1;42741 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10424 B12480.69;18737 B12480.70;20503 B12480.71;20551 B12480.72;21301 B12480.73;27337 B12480.74;29414 B12480.75;29492 B12480.76;31930 B12480.77;28590 B12480.78;30027 B12480.79;32902 B12480.80;34107 B12480.81;37317 B12480.82;37647 B12480.83;39516 B12480.84;40097 B12480.85;28787 B12480.86;32960 B12480.87;30070 B12480.88;34198 B12480.89;37396 B12480.90;39607 B12480.91;37698 B12480.92;40202 B12480.93;40996 B12480.94;41267 B12480.95;41359 B12480.96;41978 B12480.97;42146 B12480.98;42400 B12480.99;42512 B12480.100;42741 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2869657) 67108864, degreeTerms% "10418 1;10423 -1;19148 -1;20503 -1;21136 -1;21301 -1;27873 -1;29414 -1;31770 -1;31930 -1;27971 -1;30027 -1;33446 -1;34107 -1;35786 -1;37647 -1;39944 -1;40097 -1;32710 -1;32960 -1;33934 -1;34198 -1;39268 -1;39607 -1;40005 -1;40202 -1;41145 -1;41267 -1;41926 -1;41978 -1;42335 -1;42400 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10423 B12480.69;19148 B12480.102;20503 B12480.71;21136 B12480.103;21301 B12480.73;27873 B12480.104;29414 B12480.75;31770 B12480.105;31930 B12480.77;27971 B12480.106;30027 B12480.79;33446 B12480.107;34107 B12480.81;35786 B12480.108;37647 B12480.83;39944 B12480.109;40097 B12480.85;32710 B12480.110;32960 B12480.87;33934 B12480.111;34198 B12480.89;39268 B12480.112;39607 B12480.91;40005 B12480.113;40202 B12480.93;41145 B12480.133;41267 B12480.95;41926 B12480.134;41978 B12480.97;42335 B12480.116;42400 B12480.99;42621 B12480.117;42741 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1000593) 33554432, degreeTerms% "10418 1;10422 -1;19640 -1;20551 -1;21136 -1;21301 -1;29004 -1;29492 -1;31770 -1;31930 -1;32644 -1;32902 -1;33446 -1;34107 -1;39190 -1;39516 -1;39944 -1;40097 -1;29393 -1;30070 -1;33934 -1;34198 -1;37603 -1;37698 -1;40005 -1;40202 -1;41189 -1;41359 -1;41926 -1;41978 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10422 B12480.69;19640 B12480.118;20551 B12480.72;21136 B12480.103;21301 B12480.73;29004 B12480.119;29492 B12480.76;31770 B12480.105;31930 B12480.77;32644 B12480.120;32902 B12480.80;33446 B12480.107;34107 B12480.81;39190 B12480.121;39516 B12480.84;39944 B12480.109;40097 B12480.85;29393 B12480.122;30070 B12480.88;33934 B12480.111;34198 B12480.89;37603 B12480.123;37698 B12480.92;40005 B12480.113;40202 B12480.93;41189 B12480.124;41359 B12480.96;41926 B12480.134;41978 B12480.97;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-198671) 8388608, degreeTerms% "10418 1;10421 -1;25787 -1;27337 -1;27873 -1;29414 -1;29004 -1;29492 -1;31770 -1;31930 -1;33178 -1;37317 -1;35786 -1;37647 -1;39190 -1;39516 -1;39944 -1;40097 -1;37093 -1;37396 -1;39268 -1;39607 -1;37603 -1;37698 -1;40005 -1;40202 -1;42090 -1;42146 -1;42335 -1;42400 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10421 B12480.69;25787 B12480.126;27337 B12480.74;27873 B12480.104;29414 B12480.75;29004 B12480.119;29492 B12480.76;31770 B12480.105;31930 B12480.77;33178 B12480.127;37317 B12480.82;35786 B12480.108;37647 B12480.83;39190 B12480.121;39516 B12480.84;39944 B12480.109;40097 B12480.85;37093 B12480.128;37396 B12480.90;39268 B12480.112;39607 B12480.91;37603 B12480.123;37698 B12480.92;40005 B12480.113;40202 B12480.93;42090 B12480.129;42146 B12480.98;42335 B12480.116;42400 B12480.99;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1231691) 33554432, degreeTerms% "10418 1;10420 -1;26628 -1;28590 -1;27971 -1;30027 -1;32644 -1;32902 -1;33446 -1;34107 -1;33178 -1;37317 -1;35786 -1;37647 -1;39190 -1;39516 -1;39944 -1;40097 -1;39181 -1;40996 -1;41145 -1;41267 -1;41189 -1;41359 -1;41926 -1;41978 -1;42090 -1;42146 -1;42335 -1;42400 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10420 B12480.69;26628 B12480.130;28590 B12480.78;27971 B12480.106;30027 B12480.79;32644 B12480.120;32902 B12480.80;33446 B12480.107;34107 B12480.81;33178 B12480.127;37317 B12480.82;35786 B12480.108;37647 B12480.83;39190 B12480.121;39516 B12480.84;39944 B12480.109;40097 B12480.85;39181 B12480.131;40996 B12480.94;41145 B12480.133;41267 B12480.95;41189 B12480.124;41359 B12480.96;41926 B12480.134;41978 B12480.97;42090 B12480.129;42146 B12480.98;42335 B12480.116;42400 B12480.99;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-762491) 33554432, degreeTerms% "10418 1;10419 -1;28146 -1;28787 -1;32710 -1;32960 -1;29393 -1;30070 -1;33934 -1;34198 -1;37093 -1;37396 -1;39268 -1;39607 -1;37603 -1;37698 -1;40005 -1;40202 -1;39181 -1;40996 -1;41145 -1;41267 -1;41189 -1;41359 -1;41926 -1;41978 -1;42090 -1;42146 -1;42335 -1;42400 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10419 B12480.69;28146 B12480.132;28787 B12480.86;32710 B12480.110;32960 B12480.87;29393 B12480.122;30070 B12480.88;33934 B12480.111;34198 B12480.89;37093 B12480.128;37396 B12480.90;39268 B12480.112;39607 B12480.91;37603 B12480.123;37698 B12480.92;40005 B12480.113;40202 B12480.93;39181 B12480.131;40996 B12480.94;41145 B12480.133;41267 B12480.95;41189 B12480.124;41359 B12480.96;41926 B12480.134;41978 B12480.97;42090 B12480.129;42146 B12480.98;42335 B12480.116;42400 B12480.99;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-522031) 67108864, degreeTerms% "10425 1;10431 -1;18738 -1;20504 -1;20553 -1;21302 -1;27338 -1;29416 -1;29495 -1;31931 -1;28589 -1;30025 -1;32901 -1;34106 -1;37318 -1;37648 -1;39517 -1;40098 -1;28789 -1;32961 -1;30071 -1;34199 -1;37398 -1;39609 -1;37700 -1;40204 -1;40994 -1;41266 -1;41358 -1;41977 -1;42147 -1;42401 -1;42514 -1;42742 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10431 B12480.69;18738 B12480.70;20504 B12480.71;20553 B12480.72;21302 B12480.73;27338 B12480.74;29416 B12480.75;29495 B12480.76;31931 B12480.77;28589 B12480.78;30025 B12480.79;32901 B12480.80;34106 B12480.81;37318 B12480.82;37648 B12480.83;39517 B12480.84;40098 B12480.85;28789 B12480.86;32961 B12480.87;30071 B12480.88;34199 B12480.89;37398 B12480.90;39609 B12480.91;37700 B12480.92;40204 B12480.93;40994 B12480.94;41266 B12480.95;41358 B12480.96;41977 B12480.97;42147 B12480.98;42401 B12480.99;42514 B12480.100;42742 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-629087) 33554432, degreeTerms% "10425 1;10430 -1;19149 -1;20504 -1;21137 -1;21302 -1;27874 -1;29416 -1;31771 -1;31931 -1;27970 -1;30025 -1;33445 -1;34106 -1;35788 -1;37648 -1;39945 -1;40098 -1;32711 -1;32961 -1;33935 -1;34199 -1;39270 -1;39609 -1;40007 -1;40204 -1;41144 -1;41266 -1;41925 -1;41977 -1;42336 -1;42401 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10430 B12480.69;19149 B12480.102;20504 B12480.71;21137 B12480.103;21302 B12480.73;27874 B12480.104;29416 B12480.75;31771 B12480.105;31931 B12480.77;27970 B12480.106;30025 B12480.79;33445 B12480.107;34106 B12480.81;35788 B12480.108;37648 B12480.83;39945 B12480.109;40098 B12480.85;32711 B12480.110;32961 B12480.87;33935 B12480.111;34199 B12480.89;39270 B12480.112;39609 B12480.91;40007 B12480.113;40204 B12480.93;41144 B12480.114;41266 B12480.95;41925 B12480.115;41977 B12480.97;42336 B12480.116;42401 B12480.99;42622 B12480.117;42742 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-337759) 33554432, degreeTerms% "10425 1;10429 -1;19642 -1;20553 -1;21137 -1;21302 -1;29006 -1;29495 -1;31771 -1;31931 -1;32643 -1;32901 -1;33445 -1;34106 -1;39191 -1;39517 -1;39945 -1;40098 -1;29394 -1;30071 -1;33935 -1;34199 -1;37605 -1;37700 -1;40007 -1;40204 -1;41188 -1;41358 -1;41925 -1;41977 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10429 B12480.69;19642 B12480.118;20553 B12480.72;21137 B12480.103;21302 B12480.73;29006 B12480.119;29495 B12480.76;31771 B12480.105;31931 B12480.77;32643 B12480.120;32901 B12480.80;33445 B12480.107;34106 B12480.81;39191 B12480.121;39517 B12480.84;39945 B12480.109;40098 B12480.85;29394 B12480.122;30071 B12480.88;33935 B12480.111;34199 B12480.89;37605 B12480.123;37700 B12480.92;40007 B12480.113;40204 B12480.93;41188 B12480.124;41358 B12480.96;41925 B12480.115;41977 B12480.97;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-22681) 33554432, degreeTerms% "10425 1;10428 -1;25818 -1;27338 -1;27874 -1;29416 -1;29006 -1;29495 -1;31771 -1;31931 -1;33202 -1;37318 -1;35788 -1;37648 -1;39191 -1;39517 -1;39945 -1;40098 -1;37108 -1;37398 -1;39270 -1;39609 -1;37605 -1;37700 -1;40007 -1;40204 -1;42091 -1;42147 -1;42336 -1;42401 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10428 B12480.69;25818 B12480.126;27338 B12480.74;27874 B12480.104;29416 B12480.75;29006 B12480.119;29495 B12480.76;31771 B12480.105;31931 B12480.77;33202 B12480.127;37318 B12480.82;35788 B12480.108;37648 B12480.83;39191 B12480.121;39517 B12480.84;39945 B12480.109;40098 B12480.85;37108 B12480.128;37398 B12480.90;39270 B12480.112;39609 B12480.91;37605 B12480.123;37700 B12480.92;40007 B12480.113;40204 B12480.93;42091 B12480.129;42147 B12480.98;42336 B12480.116;42401 B12480.99;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-195739) 8388608, degreeTerms% "10425 1;10427 -1;26600 -1;28589 -1;27970 -1;30025 -1;32643 -1;32901 -1;33445 -1;34106 -1;33202 -1;37318 -1;35788 -1;37648 -1;39191 -1;39517 -1;39945 -1;40098 -1;39130 -1;40994 -1;41144 -1;41266 -1;41188 -1;41358 -1;41925 -1;41977 -1;42091 -1;42147 -1;42336 -1;42401 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10427 B12480.69;26600 B12480.130;28589 B12480.78;27970 B12480.106;30025 B12480.79;32643 B12480.120;32901 B12480.80;33445 B12480.107;34106 B12480.81;33202 B12480.127;37318 B12480.82;35788 B12480.108;37648 B12480.83;39191 B12480.121;39517 B12480.84;39945 B12480.109;40098 B12480.85;39130 B12480.131;40994 B12480.94;41144 B12480.114;41266 B12480.95;41188 B12480.124;41358 B12480.96;41925 B12480.115;41977 B12480.97;42091 B12480.129;42147 B12480.98;42336 B12480.116;42401 B12480.99;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-218617) 67108864, degreeTerms% "10425 1;10426 -1;28147 -1;28789 -1;32711 -1;32961 -1;29394 -1;30071 -1;33935 -1;34199 -1;37108 -1;37398 -1;39270 -1;39609 -1;37605 -1;37700 -1;40007 -1;40204 -1;39130 -1;40994 -1;41144 -1;41266 -1;41188 -1;41358 -1;41925 -1;41977 -1;42091 -1;42147 -1;42336 -1;42401 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10426 B12480.69;28147 B12480.132;28789 B12480.86;32711 B12480.110;32961 B12480.87;29394 B12480.122;30071 B12480.88;33935 B12480.111;34199 B12480.89;37108 B12480.128;37398 B12480.90;39270 B12480.112;39609 B12480.91;37605 B12480.123;37700 B12480.92;40007 B12480.113;40204 B12480.93;39130 B12480.131;40994 B12480.94;41144 B12480.114;41266 B12480.95;41188 B12480.124;41358 B12480.96;41925 B12480.115;41977 B12480.97;42091 B12480.129;42147 B12480.98;42336 B12480.116;42401 B12480.99;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-595903) 33554432, degreeTerms% "10432 1;10438 -1;18739 -1;20505 -1;20552 -1;21303 -1;27340 -1;29417 -1;29494 -1;31932 -1;28592 -1;30028 -1;32903 -1;34108 -1;37320 -1;37649 -1;39518 -1;40099 -1;28776 -1;32959 -1;30068 -1;34197 -1;37397 -1;39608 -1;37699 -1;40203 -1;40995 -1;41268 -1;41357 -1;41979 -1;42148 -1;42402 -1;42513 -1;42743 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10438 B12480.69;18739 B12480.70;20505 B12480.71;20552 B12480.72;21303 B12480.73;27340 B12480.74;29417 B12480.75;29494 B12480.76;31932 B12480.77;28592 B12480.78;30028 B12480.79;32903 B12480.80;34108 B12480.81;37320 B12480.82;37649 B12480.83;39518 B12480.84;40099 B12480.85;28776 B12480.86;32959 B12480.87;30068 B12480.88;34197 B12480.89;37397 B12480.90;39608 B12480.91;37699 B12480.92;40203 B12480.93;40995 B12480.94;41268 B12480.95;41357 B12480.96;41979 B12480.97;42148 B12480.98;42402 B12480.99;42513 B12480.100;42743 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (104667) 33554432, degreeTerms% "10432 1;10437 -1;19150 -1;20505 -1;21138 -1;21303 -1;27875 -1;29417 -1;31772 -1;31932 -1;27972 -1;30028 -1;33447 -1;34108 -1;35790 -1;37649 -1;39946 -1;40099 -1;32709 -1;32959 -1;33933 -1;34197 -1;39269 -1;39608 -1;40006 -1;40203 -1;41145 -1;41268 -1;41926 -1;41979 -1;42337 -1;42402 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10437 B12480.69;19150 B12480.102;20505 B12480.71;21138 B12480.103;21303 B12480.73;27875 B12480.104;29417 B12480.75;31772 B12480.105;31932 B12480.77;27972 B12480.106;30028 B12480.79;33447 B12480.107;34108 B12480.81;35790 B12480.108;37649 B12480.83;39946 B12480.109;40099 B12480.85;32709 B12480.110;32959 B12480.87;33933 B12480.111;34197 B12480.89;39269 B12480.112;39608 B12480.91;40006 B12480.113;40203 B12480.93;41145 B12480.114;41268 B12480.95;41926 B12480.115;41979 B12480.97;42337 B12480.116;42402 B12480.99;42623 B12480.117;42743 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-21701) 16777216, degreeTerms% "10432 1;10436 -1;19641 -1;20552 -1;21138 -1;21303 -1;29005 -1;29494 -1;31772 -1;31932 -1;32645 -1;32903 -1;33447 -1;34108 -1;39192 -1;39518 -1;39946 -1;40099 -1;29386 -1;30068 -1;33933 -1;34197 -1;37604 -1;37699 -1;40006 -1;40203 -1;41187 -1;41357 -1;41926 -1;41979 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10436 B12480.69;19641 B12480.118;20552 B12480.72;21138 B12480.103;21303 B12480.73;29005 B12480.119;29494 B12480.76;31772 B12480.105;31932 B12480.77;32645 B12480.120;32903 B12480.80;33447 B12480.107;34108 B12480.81;39192 B12480.121;39518 B12480.84;39946 B12480.109;40099 B12480.85;29386 B12480.122;30068 B12480.88;33933 B12480.111;34197 B12480.89;37604 B12480.123;37699 B12480.92;40006 B12480.113;40203 B12480.93;41187 B12480.124;41357 B12480.96;41926 B12480.115;41979 B12480.97;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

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

end EN.Certificate.ReplayDegreeRows.Rows12496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (11607) 2097152, degreeTerms% "10432 1;10435 -1;25819 -1;27340 -1;27875 -1;29417 -1;29005 -1;29494 -1;31772 -1;31932 -1;33220 -1;37320 -1;35790 -1;37649 -1;39192 -1;39518 -1;39946 -1;40099 -1;37098 -1;37397 -1;39269 -1;39608 -1;37604 -1;37699 -1;40006 -1;40203 -1;42092 -1;42148 -1;42337 -1;42402 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10435 B12480.69;25819 B12480.126;27340 B12480.74;27875 B12480.104;29417 B12480.75;29005 B12480.119;29494 B12480.76;31772 B12480.105;31932 B12480.77;33220 B12480.127;37320 B12480.82;35790 B12480.108;37649 B12480.83;39192 B12480.121;39518 B12480.84;39946 B12480.109;40099 B12480.85;37098 B12480.128;37397 B12480.90;39269 B12480.112;39608 B12480.91;37604 B12480.123;37699 B12480.92;40006 B12480.113;40203 B12480.93;42092 B12480.129;42148 B12480.98;42337 B12480.116;42402 B12480.99;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (359447) 67108864, degreeTerms% "10432 1;10434 -1;26629 -1;28592 -1;27972 -1;30028 -1;32645 -1;32903 -1;33447 -1;34108 -1;33220 -1;37320 -1;35790 -1;37649 -1;39192 -1;39518 -1;39946 -1;40099 -1;39164 -1;40995 -1;41145 -1;41268 -1;41187 -1;41357 -1;41926 -1;41979 -1;42092 -1;42148 -1;42337 -1;42402 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10434 B12480.69;26629 B12480.130;28592 B12480.78;27972 B12480.106;30028 B12480.79;32645 B12480.120;32903 B12480.80;33447 B12480.107;34108 B12480.81;33220 B12480.127;37320 B12480.82;35790 B12480.108;37649 B12480.83;39192 B12480.121;39518 B12480.84;39946 B12480.109;40099 B12480.85;39164 B12480.131;40995 B12480.94;41145 B12480.114;41268 B12480.95;41187 B12480.124;41357 B12480.96;41926 B12480.115;41979 B12480.97;42092 B12480.129;42148 B12480.98;42337 B12480.116;42402 B12480.99;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-390911) 67108864, degreeTerms% "10432 1;10433 -1;28136 -1;28776 -1;32709 -1;32959 -1;29386 -1;30068 -1;33933 -1;34197 -1;37098 -1;37397 -1;39269 -1;39608 -1;37604 -1;37699 -1;40006 -1;40203 -1;39164 -1;40995 -1;41145 -1;41268 -1;41187 -1;41357 -1;41926 -1;41979 -1;42092 -1;42148 -1;42337 -1;42402 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10433 B12480.69;28136 B12480.132;28776 B12480.86;32709 B12480.110;32959 B12480.87;29386 B12480.122;30068 B12480.88;33933 B12480.111;34197 B12480.89;37098 B12480.128;37397 B12480.90;39269 B12480.112;39608 B12480.91;37604 B12480.123;37699 B12480.92;40006 B12480.113;40203 B12480.93;39164 B12480.131;40995 B12480.94;41145 B12480.114;41268 B12480.95;41187 B12480.124;41357 B12480.96;41926 B12480.115;41979 B12480.97;42092 B12480.129;42148 B12480.98;42337 B12480.116;42402 B12480.99;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1016007) 67108864, degreeTerms% "10439 1;10445 -1;18741 -1;20506 -1;20554 -1;21304 -1;27342 -1;29418 -1;29496 -1;31933 -1;28593 -1;30025 -1;32904 -1;34109 -1;37322 -1;37648 -1;39519 -1;40101 -1;28790 -1;32962 -1;30072 -1;34200 -1;37399 -1;39610 -1;37701 -1;40205 -1;40997 -1;41270 -1;41360 -1;41981 -1;42152 -1;42407 -1;42519 -1;42744 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10445 B12480.69;18741 B12480.70;20506 B12480.71;20554 B12480.72;21304 B12480.73;27342 B12480.74;29418 B12480.75;29496 B12480.76;31933 B12480.77;28593 B12480.78;30025 B12480.135;32904 B12480.80;34109 B12480.81;37322 B12480.82;37648 B12480.136;39519 B12480.84;40101 B12480.85;28790 B12480.86;32962 B12480.87;30072 B12480.88;34200 B12480.89;37399 B12480.90;39610 B12480.91;37701 B12480.92;40205 B12480.93;40997 B12480.94;41270 B12480.95;41360 B12480.96;41981 B12480.97;42152 B12480.98;42407 B12480.99;42519 B12480.100;42744 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1530187) 33554432, degreeTerms% "10439 1;10444 -1;19144 -1;20506 -1;21132 -1;21304 -1;27870 -1;29418 -1;31773 -1;31933 -1;27966 -1;30025 -1;33441 -1;34109 -1;35785 -1;37648 -1;39947 -1;40101 -1;32712 -1;32962 -1;33936 -1;34200 -1;39271 -1;39610 -1;40008 -1;40205 -1;41146 -1;41270 -1;41927 -1;41981 -1;42342 -1;42407 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10444 B12480.69;19144 B12480.102;20506 B12480.71;21132 B12480.103;21304 B12480.73;27870 B12480.104;29418 B12480.75;31773 B12480.105;31933 B12480.77;27966 B12480.106;30025 B12480.135;33441 B12480.107;34109 B12480.81;35785 B12480.108;37648 B12480.136;39947 B12480.109;40101 B12480.85;32712 B12480.110;32962 B12480.87;33936 B12480.111;34200 B12480.89;39271 B12480.112;39610 B12480.91;40008 B12480.113;40205 B12480.93;41146 B12480.114;41270 B12480.95;41927 B12480.115;41981 B12480.97;42342 B12480.116;42407 B12480.99;42624 B12480.117;42744 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1057233) 67108864, degreeTerms% "10439 1;10443 -1;19609 -1;20554 -1;21132 -1;21304 -1;29007 -1;29496 -1;31773 -1;31933 -1;32646 -1;32904 -1;33441 -1;34109 -1;39193 -1;39519 -1;39947 -1;40101 -1;29352 -1;30072 -1;33936 -1;34200 -1;37606 -1;37701 -1;40008 -1;40205 -1;41190 -1;41360 -1;41927 -1;41981 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10443 B12480.69;19609 B12480.118;20554 B12480.72;21132 B12480.103;21304 B12480.73;29007 B12480.119;29496 B12480.76;31773 B12480.105;31933 B12480.77;32646 B12480.120;32904 B12480.80;33441 B12480.107;34109 B12480.81;39193 B12480.121;39519 B12480.84;39947 B12480.109;40101 B12480.85;29352 B12480.122;30072 B12480.88;33936 B12480.111;34200 B12480.89;37606 B12480.123;37701 B12480.92;40008 B12480.113;40205 B12480.93;41190 B12480.124;41360 B12480.96;41927 B12480.115;41981 B12480.97;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-788293) 67108864, degreeTerms% "10439 1;10442 -1;25820 -1;27342 -1;27870 -1;29418 -1;29007 -1;29496 -1;31773 -1;31933 -1;33219 -1;37322 -1;35785 -1;37648 -1;39193 -1;39519 -1;39947 -1;40101 -1;37109 -1;37399 -1;39271 -1;39610 -1;37606 -1;37701 -1;40008 -1;40205 -1;42096 -1;42152 -1;42342 -1;42407 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10442 B12480.69;25820 B12480.126;27342 B12480.74;27870 B12480.104;29418 B12480.75;29007 B12480.119;29496 B12480.76;31773 B12480.105;31933 B12480.77;33219 B12480.127;37322 B12480.82;35785 B12480.108;37648 B12480.136;39193 B12480.121;39519 B12480.84;39947 B12480.109;40101 B12480.85;37109 B12480.128;37399 B12480.90;39271 B12480.112;39610 B12480.91;37606 B12480.123;37701 B12480.92;40008 B12480.113;40205 B12480.93;42096 B12480.129;42152 B12480.98;42342 B12480.116;42407 B12480.99;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2299317) 67108864, degreeTerms% "10439 1;10441 -1;26626 -1;28593 -1;27966 -1;30025 -1;32646 -1;32904 -1;33441 -1;34109 -1;33219 -1;37322 -1;35785 -1;37648 -1;39193 -1;39519 -1;39947 -1;40101 -1;39180 -1;40997 -1;41146 -1;41270 -1;41190 -1;41360 -1;41927 -1;41981 -1;42096 -1;42152 -1;42342 -1;42407 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10441 B12480.69;26626 B12480.130;28593 B12480.78;27966 B12480.106;30025 B12480.135;32646 B12480.120;32904 B12480.80;33441 B12480.107;34109 B12480.81;33219 B12480.127;37322 B12480.82;35785 B12480.108;37648 B12480.136;39193 B12480.121;39519 B12480.84;39947 B12480.109;40101 B12480.85;39180 B12480.131;40997 B12480.94;41146 B12480.114;41270 B12480.95;41190 B12480.124;41360 B12480.96;41927 B12480.115;41981 B12480.97;42096 B12480.129;42152 B12480.98;42342 B12480.116;42407 B12480.99;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-483403) 67108864, degreeTerms% "10439 1;10440 -1;28148 -1;28790 -1;32712 -1;32962 -1;29352 -1;30072 -1;33936 -1;34200 -1;37109 -1;37399 -1;39271 -1;39610 -1;37606 -1;37701 -1;40008 -1;40205 -1;39180 -1;40997 -1;41146 -1;41270 -1;41190 -1;41360 -1;41927 -1;41981 -1;42096 -1;42152 -1;42342 -1;42407 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10440 B12480.69;28148 B12480.132;28790 B12480.86;32712 B12480.110;32962 B12480.87;29352 B12480.122;30072 B12480.88;33936 B12480.111;34200 B12480.89;37109 B12480.128;37399 B12480.90;39271 B12480.112;39610 B12480.91;37606 B12480.123;37701 B12480.92;40008 B12480.113;40205 B12480.93;39180 B12480.131;40997 B12480.94;41146 B12480.114;41270 B12480.95;41190 B12480.124;41360 B12480.96;41927 B12480.115;41981 B12480.97;42096 B12480.129;42152 B12480.98;42342 B12480.116;42407 B12480.99;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-29723) 33554432, degreeTerms% "10446 1;10452 -1;18742 -1;20507 -1;20557 -1;21305 -1;27341 -1;29419 -1;29500 -1;31934 -1;28594 -1;30026 -1;32905 -1;34111 -1;37321 -1;37646 -1;39520 -1;40102 -1;28795 -1;32966 -1;30077 -1;34206 -1;37402 -1;39614 -1;37705 -1;40210 -1;40999 -1;41271 -1;41365 -1;41982 -1;42153 -1;42408 -1;42522 -1;42745 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10452 B12480.69;18742 B12480.70;20507 B12480.71;20557 B12480.72;21305 B12480.73;27341 B12480.74;29419 B12480.75;29500 B12480.76;31934 B12480.77;28594 B12480.78;30026 B12480.135;32905 B12480.80;34111 B12480.81;37321 B12480.82;37646 B12480.136;39520 B12480.84;40102 B12480.85;28795 B12480.86;32966 B12480.87;30077 B12480.88;34206 B12480.89;37402 B12480.90;39614 B12480.91;37705 B12480.92;40210 B12480.93;40999 B12480.94;41271 B12480.95;41365 B12480.96;41982 B12480.97;42153 B12480.98;42408 B12480.99;42522 B12480.100;42745 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1706009) 67108864, degreeTerms% "10446 1;10451 -1;19145 -1;20507 -1;21133 -1;21305 -1;27869 -1;29419 -1;31774 -1;31934 -1;27967 -1;30026 -1;33443 -1;34111 -1;35775 -1;37646 -1;39948 -1;40102 -1;32717 -1;32966 -1;33942 -1;34206 -1;39275 -1;39614 -1;40013 -1;40210 -1;41147 -1;41271 -1;41928 -1;41982 -1;42343 -1;42408 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10451 B12480.69;19145 B12480.102;20507 B12480.71;21133 B12480.103;21305 B12480.73;27869 B12480.104;29419 B12480.75;31774 B12480.105;31934 B12480.77;27967 B12480.106;30026 B12480.135;33443 B12480.107;34111 B12480.81;35775 B12480.108;37646 B12480.136;39948 B12480.109;40102 B12480.85;32717 B12480.110;32966 B12480.87;33942 B12480.111;34206 B12480.89;39275 B12480.112;39614 B12480.91;40013 B12480.113;40210 B12480.93;41147 B12480.133;41271 B12480.95;41928 B12480.134;41982 B12480.97;42343 B12480.116;42408 B12480.99;42625 B12480.117;42745 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-510755) 33554432, degreeTerms% "10446 1;10450 -1;19643 -1;20557 -1;21133 -1;21305 -1;29011 -1;29500 -1;31774 -1;31934 -1;32647 -1;32905 -1;33443 -1;34111 -1;39194 -1;39520 -1;39948 -1;40102 -1;29397 -1;30077 -1;33942 -1;34206 -1;37610 -1;37705 -1;40013 -1;40210 -1;41195 -1;41365 -1;41928 -1;41982 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10450 B12480.69;19643 B12480.118;20557 B12480.72;21133 B12480.103;21305 B12480.73;29011 B12480.119;29500 B12480.76;31774 B12480.105;31934 B12480.77;32647 B12480.120;32905 B12480.80;33443 B12480.107;34111 B12480.81;39194 B12480.121;39520 B12480.84;39948 B12480.109;40102 B12480.85;29397 B12480.122;30077 B12480.88;33942 B12480.111;34206 B12480.89;37610 B12480.123;37705 B12480.92;40013 B12480.113;40210 B12480.93;41195 B12480.124;41365 B12480.96;41928 B12480.134;41982 B12480.97;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-783493) 67108864, degreeTerms% "10446 1;10449 -1;25796 -1;27341 -1;27869 -1;29419 -1;29011 -1;29500 -1;31774 -1;31934 -1;33168 -1;37321 -1;35775 -1;37646 -1;39194 -1;39520 -1;39948 -1;40102 -1;37111 -1;37402 -1;39275 -1;39614 -1;37610 -1;37705 -1;40013 -1;40210 -1;42097 -1;42153 -1;42343 -1;42408 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10449 B12480.69;25796 B12480.126;27341 B12480.74;27869 B12480.104;29419 B12480.75;29011 B12480.119;29500 B12480.76;31774 B12480.105;31934 B12480.77;33168 B12480.127;37321 B12480.82;35775 B12480.108;37646 B12480.136;39194 B12480.121;39520 B12480.84;39948 B12480.109;40102 B12480.85;37111 B12480.128;37402 B12480.90;39275 B12480.112;39614 B12480.91;37610 B12480.123;37705 B12480.92;40013 B12480.113;40210 B12480.93;42097 B12480.137;42153 B12480.98;42343 B12480.116;42408 B12480.99;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1006597) 67108864, degreeTerms% "10446 1;10448 -1;26625 -1;28594 -1;27967 -1;30026 -1;32647 -1;32905 -1;33443 -1;34111 -1;33168 -1;37321 -1;35775 -1;37646 -1;39194 -1;39520 -1;39948 -1;40102 -1;39175 -1;40999 -1;41147 -1;41271 -1;41195 -1;41365 -1;41928 -1;41982 -1;42097 -1;42153 -1;42343 -1;42408 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10448 B12480.69;26625 B12480.130;28594 B12480.78;27967 B12480.106;30026 B12480.135;32647 B12480.120;32905 B12480.80;33443 B12480.107;34111 B12480.81;33168 B12480.127;37321 B12480.82;35775 B12480.108;37646 B12480.136;39194 B12480.121;39520 B12480.84;39948 B12480.109;40102 B12480.85;39175 B12480.131;40999 B12480.94;41147 B12480.133;41271 B12480.95;41195 B12480.124;41365 B12480.96;41928 B12480.134;41982 B12480.97;42097 B12480.137;42153 B12480.98;42343 B12480.116;42408 B12480.99;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-259661) 67108864, degreeTerms% "10446 1;10447 -1;28153 -1;28795 -1;32717 -1;32966 -1;29397 -1;30077 -1;33942 -1;34206 -1;37111 -1;37402 -1;39275 -1;39614 -1;37610 -1;37705 -1;40013 -1;40210 -1;39175 -1;40999 -1;41147 -1;41271 -1;41195 -1;41365 -1;41928 -1;41982 -1;42097 -1;42153 -1;42343 -1;42408 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10447 B12480.69;28153 B12480.132;28795 B12480.86;32717 B12480.110;32966 B12480.87;29397 B12480.122;30077 B12480.88;33942 B12480.111;34206 B12480.89;37111 B12480.128;37402 B12480.90;39275 B12480.112;39614 B12480.91;37610 B12480.123;37705 B12480.92;40013 B12480.113;40210 B12480.93;39175 B12480.131;40999 B12480.94;41147 B12480.133;41271 B12480.95;41195 B12480.124;41365 B12480.96;41928 B12480.134;41982 B12480.97;42097 B12480.137;42153 B12480.98;42343 B12480.116;42408 B12480.99;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-248795) 67108864, degreeTerms% "10453 1;10459 -1;18743 -1;20508 -1;20558 -1;21306 -1;27343 -1;29421 -1;29501 -1;31935 -1;28595 -1;30028 -1;32906 -1;34112 -1;37323 -1;37649 -1;39521 -1;40103 -1;28793 -1;32965 -1;30076 -1;34205 -1;37403 -1;39615 -1;37706 -1;40211 -1;40998 -1;41272 -1;41364 -1;41983 -1;42154 -1;42409 -1;42523 -1;42746 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10459 B12480.69;18743 B12480.70;20508 B12480.71;20558 B12480.72;21306 B12480.73;27343 B12480.74;29421 B12480.75;29501 B12480.76;31935 B12480.77;28595 B12480.78;30028 B12480.135;32906 B12480.80;34112 B12480.81;37323 B12480.82;37649 B12480.136;39521 B12480.84;40103 B12480.85;28793 B12480.86;32965 B12480.87;30076 B12480.88;34205 B12480.89;37403 B12480.90;39615 B12480.91;37706 B12480.92;40211 B12480.93;40998 B12480.94;41272 B12480.95;41364 B12480.96;41983 B12480.97;42154 B12480.98;42409 B12480.99;42523 B12480.100;42746 B12480.101"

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

end EN.Certificate.ReplayDegreeRows.Rows12512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-213915) 16777216, degreeTerms% "10453 1;10458 -1;19146 -1;20508 -1;21135 -1;21306 -1;27872 -1;29421 -1;31776 -1;31935 -1;27969 -1;30028 -1;33444 -1;34112 -1;35784 -1;37649 -1;39949 -1;40103 -1;32715 -1;32965 -1;33941 -1;34205 -1;39276 -1;39615 -1;40014 -1;40211 -1;41147 -1;41272 -1;41928 -1;41983 -1;42344 -1;42409 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10458 B12480.69;19146 B12480.102;20508 B12480.71;21135 B12480.103;21306 B12480.73;27872 B12480.104;29421 B12480.75;31776 B12480.105;31935 B12480.77;27969 B12480.106;30028 B12480.135;33444 B12480.107;34112 B12480.81;35784 B12480.108;37649 B12480.136;39949 B12480.109;40103 B12480.85;32715 B12480.110;32965 B12480.87;33941 B12480.111;34205 B12480.89;39276 B12480.112;39615 B12480.91;40014 B12480.113;40211 B12480.93;41147 B12480.114;41272 B12480.95;41928 B12480.115;41983 B12480.97;42344 B12480.116;42409 B12480.99;42626 B12480.117;42746 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1277081) 67108864, degreeTerms% "10453 1;10457 -1;19644 -1;20558 -1;21135 -1;21306 -1;29012 -1;29501 -1;31776 -1;31935 -1;32648 -1;32906 -1;33444 -1;34112 -1;39195 -1;39521 -1;39949 -1;40103 -1;29395 -1;30076 -1;33941 -1;34205 -1;37611 -1;37706 -1;40014 -1;40211 -1;41194 -1;41364 -1;41928 -1;41983 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10457 B12480.69;19644 B12480.118;20558 B12480.72;21135 B12480.103;21306 B12480.73;29012 B12480.119;29501 B12480.76;31776 B12480.105;31935 B12480.77;32648 B12480.120;32906 B12480.80;33444 B12480.107;34112 B12480.81;39195 B12480.121;39521 B12480.84;39949 B12480.109;40103 B12480.85;29395 B12480.122;30076 B12480.88;33941 B12480.111;34205 B12480.89;37611 B12480.123;37706 B12480.92;40014 B12480.113;40211 B12480.93;41194 B12480.124;41364 B12480.96;41928 B12480.115;41983 B12480.97;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-647989) 33554432, degreeTerms% "10453 1;10456 -1;25821 -1;27343 -1;27872 -1;29421 -1;29012 -1;29501 -1;31776 -1;31935 -1;33218 -1;37323 -1;35784 -1;37649 -1;39195 -1;39521 -1;39949 -1;40103 -1;37113 -1;37403 -1;39276 -1;39615 -1;37611 -1;37706 -1;40014 -1;40211 -1;42098 -1;42154 -1;42344 -1;42409 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10456 B12480.69;25821 B12480.126;27343 B12480.74;27872 B12480.104;29421 B12480.75;29012 B12480.119;29501 B12480.76;31776 B12480.105;31935 B12480.77;33218 B12480.127;37323 B12480.82;35784 B12480.108;37649 B12480.136;39195 B12480.121;39521 B12480.84;39949 B12480.109;40103 B12480.85;37113 B12480.128;37403 B12480.90;39276 B12480.112;39615 B12480.91;37611 B12480.123;37706 B12480.92;40014 B12480.113;40211 B12480.93;42098 B12480.129;42154 B12480.98;42344 B12480.116;42409 B12480.99;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1816315) 67108864, degreeTerms% "10453 1;10455 -1;26627 -1;28595 -1;27969 -1;30028 -1;32648 -1;32906 -1;33444 -1;34112 -1;33218 -1;37323 -1;35784 -1;37649 -1;39195 -1;39521 -1;39949 -1;40103 -1;39157 -1;40998 -1;41147 -1;41272 -1;41194 -1;41364 -1;41928 -1;41983 -1;42098 -1;42154 -1;42344 -1;42409 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10455 B12480.69;26627 B12480.130;28595 B12480.78;27969 B12480.106;30028 B12480.135;32648 B12480.120;32906 B12480.80;33444 B12480.107;34112 B12480.81;33218 B12480.127;37323 B12480.82;35784 B12480.108;37649 B12480.136;39195 B12480.121;39521 B12480.84;39949 B12480.109;40103 B12480.85;39157 B12480.131;40998 B12480.94;41147 B12480.114;41272 B12480.95;41194 B12480.124;41364 B12480.96;41928 B12480.115;41983 B12480.97;42098 B12480.129;42154 B12480.98;42344 B12480.116;42409 B12480.99;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1638887) 67108864, degreeTerms% "10453 1;10454 -1;28151 -1;28793 -1;32715 -1;32965 -1;29395 -1;30076 -1;33941 -1;34205 -1;37113 -1;37403 -1;39276 -1;39615 -1;37611 -1;37706 -1;40014 -1;40211 -1;39157 -1;40998 -1;41147 -1;41272 -1;41194 -1;41364 -1;41928 -1;41983 -1;42098 -1;42154 -1;42344 -1;42409 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10454 B12480.69;28151 B12480.132;28793 B12480.86;32715 B12480.110;32965 B12480.87;29395 B12480.122;30076 B12480.88;33941 B12480.111;34205 B12480.89;37113 B12480.128;37403 B12480.90;39276 B12480.112;39615 B12480.91;37611 B12480.123;37706 B12480.92;40014 B12480.113;40211 B12480.93;39157 B12480.131;40998 B12480.94;41147 B12480.114;41272 B12480.95;41194 B12480.124;41364 B12480.96;41928 B12480.115;41983 B12480.97;42098 B12480.129;42154 B12480.98;42344 B12480.116;42409 B12480.99;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-23663) 67108864, degreeTerms% "10460 1;10466 -1;18744 -1;20509 -1;20555 -1;21307 -1;27344 -1;29422 -1;29497 -1;31936 -1;28598 -1;30030 -1;32908 -1;34115 -1;37324 -1;37651 -1;39523 -1;40107 -1;28791 -1;32963 -1;30074 -1;34202 -1;37400 -1;39611 -1;37703 -1;40207 -1;41001 -1;41276 -1;41363 -1;41988 -1;42155 -1;42410 -1;42520 -1;42747 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10466 B12480.69;18744 B12480.70;20509 B12480.71;20555 B12480.72;21307 B12480.73;27344 B12480.74;29422 B12480.75;29497 B12480.76;31936 B12480.77;28598 B12480.78;30030 B12480.79;32908 B12480.80;34115 B12480.81;37324 B12480.82;37651 B12480.136;39523 B12480.84;40107 B12480.85;28791 B12480.86;32963 B12480.87;30074 B12480.88;34202 B12480.89;37400 B12480.90;39611 B12480.91;37703 B12480.92;40207 B12480.93;41001 B12480.94;41276 B12480.95;41363 B12480.96;41988 B12480.97;42155 B12480.98;42410 B12480.99;42520 B12480.100;42747 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1768295) 67108864, degreeTerms% "10460 1;10465 -1;19151 -1;20509 -1;21139 -1;21307 -1;27876 -1;29422 -1;31777 -1;31936 -1;27975 -1;30030 -1;33450 -1;34115 -1;35787 -1;37651 -1;39951 -1;40107 -1;32713 -1;32963 -1;33938 -1;34202 -1;39272 -1;39611 -1;40010 -1;40207 -1;41149 -1;41276 -1;41931 -1;41988 -1;42345 -1;42410 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10465 B12480.69;19151 B12480.102;20509 B12480.71;21139 B12480.103;21307 B12480.73;27876 B12480.104;29422 B12480.75;31777 B12480.105;31936 B12480.77;27975 B12480.106;30030 B12480.79;33450 B12480.107;34115 B12480.81;35787 B12480.108;37651 B12480.136;39951 B12480.109;40107 B12480.85;32713 B12480.110;32963 B12480.87;33938 B12480.111;34202 B12480.89;39272 B12480.112;39611 B12480.91;40010 B12480.113;40207 B12480.93;41149 B12480.114;41276 B12480.95;41931 B12480.115;41988 B12480.97;42345 B12480.116;42410 B12480.99;42627 B12480.117;42747 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (158943) 33554432, degreeTerms% "10460 1;10464 -1;19618 -1;20555 -1;21139 -1;21307 -1;29008 -1;29497 -1;31777 -1;31936 -1;32651 -1;32908 -1;33450 -1;34115 -1;39197 -1;39523 -1;39951 -1;40107 -1;29362 -1;30074 -1;33938 -1;34202 -1;37608 -1;37703 -1;40010 -1;40207 -1;41193 -1;41363 -1;41931 -1;41988 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10464 B12480.69;19618 B12480.118;20555 B12480.72;21139 B12480.103;21307 B12480.73;29008 B12480.119;29497 B12480.76;31777 B12480.105;31936 B12480.77;32651 B12480.120;32908 B12480.80;33450 B12480.107;34115 B12480.81;39197 B12480.121;39523 B12480.84;39951 B12480.109;40107 B12480.85;29362 B12480.122;30074 B12480.88;33938 B12480.111;34202 B12480.89;37608 B12480.123;37703 B12480.92;40010 B12480.113;40207 B12480.93;41193 B12480.124;41363 B12480.96;41931 B12480.115;41988 B12480.97;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-182747) 16777216, degreeTerms% "10460 1;10463 -1;25804 -1;27344 -1;27876 -1;29422 -1;29008 -1;29497 -1;31777 -1;31936 -1;33187 -1;37324 -1;35787 -1;37651 -1;39197 -1;39523 -1;39951 -1;40107 -1;37103 -1;37400 -1;39272 -1;39611 -1;37608 -1;37703 -1;40010 -1;40207 -1;42099 -1;42155 -1;42345 -1;42410 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10463 B12480.69;25804 B12480.126;27344 B12480.74;27876 B12480.104;29422 B12480.75;29008 B12480.119;29497 B12480.76;31777 B12480.105;31936 B12480.77;33187 B12480.127;37324 B12480.82;35787 B12480.108;37651 B12480.136;39197 B12480.121;39523 B12480.84;39951 B12480.109;40107 B12480.85;37103 B12480.138;37400 B12480.90;39272 B12480.112;39611 B12480.91;37608 B12480.123;37703 B12480.92;40010 B12480.113;40207 B12480.93;42099 B12480.129;42155 B12480.98;42345 B12480.116;42410 B12480.99;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2153317) 67108864, degreeTerms% "10460 1;10462 -1;26630 -1;28598 -1;27975 -1;30030 -1;32651 -1;32908 -1;33450 -1;34115 -1;33187 -1;37324 -1;35787 -1;37651 -1;39197 -1;39523 -1;39951 -1;40107 -1;39182 -1;41001 -1;41149 -1;41276 -1;41193 -1;41363 -1;41931 -1;41988 -1;42099 -1;42155 -1;42345 -1;42410 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10462 B12480.69;26630 B12480.130;28598 B12480.78;27975 B12480.106;30030 B12480.79;32651 B12480.120;32908 B12480.80;33450 B12480.107;34115 B12480.81;33187 B12480.127;37324 B12480.82;35787 B12480.108;37651 B12480.136;39197 B12480.121;39523 B12480.84;39951 B12480.109;40107 B12480.85;39182 B12480.131;41001 B12480.94;41149 B12480.114;41276 B12480.95;41193 B12480.124;41363 B12480.96;41931 B12480.115;41988 B12480.97;42099 B12480.129;42155 B12480.98;42345 B12480.116;42410 B12480.99;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-312259) 16777216, degreeTerms% "10460 1;10461 -1;28149 -1;28791 -1;32713 -1;32963 -1;29362 -1;30074 -1;33938 -1;34202 -1;37103 -1;37400 -1;39272 -1;39611 -1;37608 -1;37703 -1;40010 -1;40207 -1;39182 -1;41001 -1;41149 -1;41276 -1;41193 -1;41363 -1;41931 -1;41988 -1;42099 -1;42155 -1;42345 -1;42410 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10461 B12480.69;28149 B12480.132;28791 B12480.86;32713 B12480.110;32963 B12480.87;29362 B12480.122;30074 B12480.88;33938 B12480.111;34202 B12480.89;37103 B12480.138;37400 B12480.90;39272 B12480.112;39611 B12480.91;37608 B12480.123;37703 B12480.92;40010 B12480.113;40207 B12480.93;39182 B12480.131;41001 B12480.94;41149 B12480.114;41276 B12480.95;41193 B12480.124;41363 B12480.96;41931 B12480.115;41988 B12480.97;42099 B12480.129;42155 B12480.98;42345 B12480.116;42410 B12480.99;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-459733) 16777216, degreeTerms% "10467 1;10473 -1;18745 -1;20510 -1;20556 -1;21308 -1;27346 -1;29423 -1;29499 -1;31937 -1;28596 -1;30029 -1;32907 -1;34114 -1;37326 -1;37652 -1;39524 -1;40108 -1;28792 -1;32964 -1;30075 -1;34203 -1;37401 -1;39612 -1;37704 -1;40208 -1;41000 -1;41275 -1;41362 -1;41987 -1;42156 -1;42411 -1;42521 -1;42748 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10473 B12480.69;18745 B12480.70;20510 B12480.71;20556 B12480.72;21308 B12480.73;27346 B12480.74;29423 B12480.75;29499 B12480.76;31937 B12480.77;28596 B12480.78;30029 B12480.79;32907 B12480.80;34114 B12480.81;37326 B12480.82;37652 B12480.83;39524 B12480.84;40108 B12480.85;28792 B12480.86;32964 B12480.87;30075 B12480.88;34203 B12480.89;37401 B12480.90;39612 B12480.91;37704 B12480.92;40208 B12480.93;41000 B12480.94;41275 B12480.95;41362 B12480.96;41987 B12480.97;42156 B12480.98;42411 B12480.99;42521 B12480.100;42748 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1117551) 67108864, degreeTerms% "10467 1;10472 -1;19152 -1;20510 -1;21140 -1;21308 -1;27878 -1;29423 -1;31779 -1;31937 -1;27973 -1;30029 -1;33448 -1;34114 -1;35789 -1;37652 -1;39952 -1;40108 -1;32714 -1;32964 -1;33939 -1;34203 -1;39273 -1;39612 -1;40011 -1;40208 -1;41148 -1;41275 -1;41930 -1;41987 -1;42346 -1;42411 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10472 B12480.69;19152 B12480.102;20510 B12480.71;21140 B12480.103;21308 B12480.73;27878 B12480.104;29423 B12480.75;31779 B12480.105;31937 B12480.77;27973 B12480.106;30029 B12480.79;33448 B12480.107;34114 B12480.81;35789 B12480.108;37652 B12480.83;39952 B12480.109;40108 B12480.85;32714 B12480.110;32964 B12480.87;33939 B12480.111;34203 B12480.89;39273 B12480.112;39612 B12480.91;40011 B12480.113;40208 B12480.93;41148 B12480.114;41275 B12480.95;41930 B12480.115;41987 B12480.97;42346 B12480.116;42411 B12480.99;42628 B12480.117;42748 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-138691) 4194304, degreeTerms% "10467 1;10471 -1;19626 -1;20556 -1;21140 -1;21308 -1;29010 -1;29499 -1;31779 -1;31937 -1;32649 -1;32907 -1;33448 -1;34114 -1;39198 -1;39524 -1;39952 -1;40108 -1;29379 -1;30075 -1;33939 -1;34203 -1;37609 -1;37704 -1;40011 -1;40208 -1;41192 -1;41362 -1;41930 -1;41987 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10471 B12480.69;19626 B12480.118;20556 B12480.72;21140 B12480.103;21308 B12480.73;29010 B12480.119;29499 B12480.76;31779 B12480.105;31937 B12480.77;32649 B12480.120;32907 B12480.80;33448 B12480.107;34114 B12480.81;39198 B12480.121;39524 B12480.84;39952 B12480.109;40108 B12480.85;29379 B12480.122;30075 B12480.88;33939 B12480.111;34203 B12480.89;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;41192 B12480.124;41362 B12480.96;41930 B12480.115;41987 B12480.97;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (5965) 2097152, degreeTerms% "10467 1;10470 -1;25822 -1;27346 -1;27878 -1;29423 -1;29010 -1;29499 -1;31779 -1;31937 -1;33208 -1;37326 -1;35789 -1;37652 -1;39198 -1;39524 -1;39952 -1;40108 -1;37110 -1;37401 -1;39273 -1;39612 -1;37609 -1;37704 -1;40011 -1;40208 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10470 B12480.69;25822 B12480.126;27346 B12480.74;27878 B12480.104;29423 B12480.75;29010 B12480.119;29499 B12480.76;31779 B12480.105;31937 B12480.77;33208 B12480.127;37326 B12480.82;35789 B12480.108;37652 B12480.83;39198 B12480.121;39524 B12480.84;39952 B12480.109;40108 B12480.85;37110 B12480.128;37401 B12480.90;39273 B12480.112;39612 B12480.91;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B12480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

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
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-652147) 67108864, degreeTerms% "10467 1;10469 -1;26609 -1;28596 -1;27973 -1;30029 -1;32649 -1;32907 -1;33448 -1;34114 -1;33208 -1;37326 -1;35789 -1;37652 -1;39198 -1;39524 -1;39952 -1;40108 -1;39140 -1;41000 -1;41148 -1;41275 -1;41192 -1;41362 -1;41930 -1;41987 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10469 B12480.69;26609 B12480.130;28596 B12480.78;27973 B12480.106;30029 B12480.79;32649 B12480.120;32907 B12480.80;33448 B12480.107;34114 B12480.81;33208 B12480.127;37326 B12480.82;35789 B12480.108;37652 B12480.83;39198 B12480.121;39524 B12480.84;39952 B12480.109;40108 B12480.85;39140 B12480.131;41000 B12480.94;41148 B12480.114;41275 B12480.95;41192 B12480.124;41362 B12480.96;41930 B12480.115;41987 B12480.97;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B12480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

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

end EN.Certificate.ReplayDegreeRows.Rows12528
end

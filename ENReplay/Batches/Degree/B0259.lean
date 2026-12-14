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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16512
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P076
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143
public import ENReplay.Keys.P051

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-272597) 33554432, degreeTerms% "14379 1;14382 -1;23433 -1;24108 -1;31957 -3;34624 -3;40234 -3;40855 -3;44698 -1;44772 -1;44053 -1;45068 -1;45856 -3;46124 -3;46921 -3;47083 -3;47183 -1;47224 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14382 B16512.133;23433 B16512.68;24108 B16512.69;31957 B16512.70;34624 B16512.71;31957 B16512.72;34624 B16512.73;40234 B16512.74;40855 B16512.75;31957 B16512.76;34624 B16512.77;40234 B16512.78;40855 B16512.79;40234 B16512.80;40855 B16512.81;44698 B16512.82;44772 B16512.83;44053 B16512.84;45068 B16512.85;45856 B16512.86;46124 B16512.87;45856 B16512.88;46124 B16512.89;46921 B16512.90;47083 B16512.91;45856 B16512.92;46124 B16512.93;46921 B16512.94;47083 B16512.95;46921 B16512.96;47083 B16512.97;47183 B16512.98;47224 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-272597) 33554432, degreeTerms% "14379 1;14382 -1;23433 -1;24108 -1;31957 -3;34624 -3;40234 -3;40855 -3;44698 -1;44772 -1;44053 -1;45068 -1;45856 -3;46124 -3;46921 -3;47083 -3;47183 -1;47224 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;14381 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;40490 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14381 B16512.164;30394 B16512.116;31957 B16512.70;31957 B16512.101;34624 B16512.71;37544 B16512.117;40234 B16512.74;40234 B16512.103;40855 B16512.75;37544 B16512.118;40234 B16512.78;40234 B16512.105;40855 B16512.79;42914 B16512.119;44698 B16512.82;44698 B16512.107;44772 B16512.83;40490 B16512.120;45856 B16512.86;45856 B16512.109;46124 B16512.87;43120 B16512.121;46921 B16512.90;46921 B16512.111;47083 B16512.91;43120 B16512.122;46921 B16512.94;46921 B16512.113;47083 B16512.95;43538 B16512.123;47183 B16512.98;47183 B16512.115;47224 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;14381 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;40490 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;14381 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;40490 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1088415) 67108864, degreeTerms% "14379 1;14380 -1;38011 -1;44053 -2;45068 -1;40490 -3;45856 -6;46124 -3;43120 -3;46921 -6;47083 -3;43538 -1;47183 -2;47224 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14380 B16512.67;38011 B16512.129;44053 B16512.84;44053 B16512.108;45068 B16512.85;40490 B16512.120;45856 B16512.86;45856 B16512.109;46124 B16512.87;40490 B16512.127;45856 B16512.88;45856 B16512.110;46124 B16512.89;43120 B16512.121;46921 B16512.90;46921 B16512.111;47083 B16512.91;40490 B16512.130;45856 B16512.92;45856 B16512.112;46124 B16512.93;43120 B16512.122;46921 B16512.94;46921 B16512.113;47083 B16512.95;43120 B16512.128;46921 B16512.96;46921 B16512.114;47083 B16512.97;43538 B16512.123;47183 B16512.98;47183 B16512.115;47224 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1120841) 33554432, degreeTerms% "14383 1;14388 -1;23434 -1;24110 -1;31954 -2;34625 -2;40235 -1;40856 -1;31958 -1;34627 -1;40236 -2;40857 -2;44699 -1;44773 -1;44056 -1;45072 -1;45836 -2;46127 -2;46924 -1;47086 -1;45859 -1;46128 -1;46925 -2;47087 -2;47184 -1;47225 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14388 B16512.67;23434 B16512.68;24110 B16512.69;31954 B16512.70;34625 B16512.71;31954 B16512.72;34625 B16512.73;40235 B16512.74;40856 B16512.75;31958 B16512.76;34627 B16512.77;40236 B16512.78;40857 B16512.79;40236 B16512.80;40857 B16512.81;44699 B16512.82;44773 B16512.83;44056 B16512.84;45072 B16512.85;45836 B16512.86;46127 B16512.87;45836 B16512.88;46127 B16512.89;46924 B16512.90;47086 B16512.91;45859 B16512.92;46128 B16512.93;46925 B16512.94;47087 B16512.95;46925 B16512.96;47087 B16512.97;47184 B16512.98;47225 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-817269) 33554432, degreeTerms% "14383 1;14387 -1;23445 -1;24110 -1;31977 -2;34625 -2;40253 -1;40856 -1;31988 -1;34627 -1;40254 -2;40857 -2;44709 -1;44773 -1;44074 -1;45072 -1;45840 -2;46127 -2;46945 -1;47086 -1;45876 -1;46128 -1;46946 -2;47087 -2;47191 -1;47225 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14387 B16512.67;23445 B16512.100;24110 B16512.69;31977 B16512.101;34625 B16512.71;31977 B16512.102;34625 B16512.73;40253 B16512.103;40856 B16512.75;31988 B16512.104;34627 B16512.77;40254 B16512.105;40857 B16512.79;40254 B16512.106;40857 B16512.81;44709 B16512.107;44773 B16512.83;44074 B16512.108;45072 B16512.85;45840 B16512.109;46127 B16512.87;45840 B16512.110;46127 B16512.89;46945 B16512.111;47086 B16512.91;45876 B16512.112;46128 B16512.93;46946 B16512.113;47087 B16512.95;46946 B16512.114;47087 B16512.97;47191 B16512.115;47225 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-216889) 67108864, degreeTerms% "14383 1;14386 -1;30380 -1;31954 -1;31977 -1;34625 -1;37516 -1;40235 -1;40253 -1;40856 -1;37534 -1;40236 -1;40254 -1;40857 -1;42901 -1;44699 -1;44709 -1;44773 -1;40470 -1;45836 -1;45840 -1;46127 -1;43091 -1;46924 -1;46945 -1;47086 -1;43100 -1;46925 -1;46946 -1;47087 -1;43530 -1;47184 -1;47191 -1;47225 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14386 B16512.131;30380 B16512.116;31954 B16512.70;31977 B16512.101;34625 B16512.71;37516 B16512.117;40235 B16512.74;40253 B16512.103;40856 B16512.75;37534 B16512.118;40236 B16512.78;40254 B16512.105;40857 B16512.79;42901 B16512.119;44699 B16512.82;44709 B16512.107;44773 B16512.83;40470 B16512.120;45836 B16512.86;45840 B16512.109;46127 B16512.87;43091 B16512.121;46924 B16512.90;46945 B16512.111;47086 B16512.91;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B16512.95;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-216889) 67108864, degreeTerms% "14383 1;14386 -1;30380 -1;31954 -1;31977 -1;34625 -1;37516 -1;40235 -1;40253 -1;40856 -1;37534 -1;40236 -1;40254 -1;40857 -1;42901 -1;44699 -1;44709 -1;44773 -1;40470 -1;45836 -1;45840 -1;46127 -1;43091 -1;46924 -1;46945 -1;47086 -1;43100 -1;46925 -1;46946 -1;47087 -1;43530 -1;47184 -1;47191 -1;47225 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1573861) 67108864, degreeTerms% "14383 1;14385 -1;30395 -1;31958 -1;31988 -1;34627 -1;37534 -2;40236 -2;40254 -2;40857 -2;42901 -1;44699 -1;44709 -1;44773 -1;40492 -1;45859 -1;45876 -1;46128 -1;43100 -2;46925 -2;46946 -2;47087 -2;43530 -1;47184 -1;47191 -1;47225 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14385 B16512.67;30395 B16512.132;31958 B16512.76;31988 B16512.104;34627 B16512.77;37534 B16512.118;40236 B16512.78;40254 B16512.105;40857 B16512.79;37534 B16512.126;40236 B16512.80;40254 B16512.106;40857 B16512.81;42901 B16512.119;44699 B16512.82;44709 B16512.107;44773 B16512.83;40492 B16512.130;45859 B16512.92;45876 B16512.112;46128 B16512.93;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B16512.95;43100 B16512.128;46925 B16512.96;46946 B16512.114;47087 B16512.97;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-153873) 33554432, degreeTerms% "14383 1;14384 -1;38013 -1;44056 -1;44074 -1;45072 -1;40470 -2;45836 -2;45840 -2;46127 -2;43091 -1;46924 -1;46945 -1;47086 -1;40492 -1;45859 -1;45876 -1;46128 -1;43100 -2;46925 -2;46946 -2;47087 -2;43530 -1;47184 -1;47191 -1;47225 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14384 B16512.67;38013 B16512.129;44056 B16512.84;44074 B16512.108;45072 B16512.85;40470 B16512.120;45836 B16512.86;45840 B16512.109;46127 B16512.87;40470 B16512.127;45836 B16512.88;45840 B16512.110;46127 B16512.89;43091 B16512.121;46924 B16512.90;46945 B16512.111;47086 B16512.91;40492 B16512.130;45859 B16512.92;45876 B16512.112;46128 B16512.93;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B16512.95;43100 B16512.128;46925 B16512.96;46946 B16512.114;47087 B16512.97;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-64075) 67108864, degreeTerms% "14389 1;14393 -1;23446 -1;24111 -1;31972 -2;34628 -2;40256 -1;40858 -1;31989 -1;34634 -1;40259 -2;40860 -2;44711 -1;44774 -1;44082 -1;45082 -1;45833 -2;46136 -2;46956 -1;47097 -1;45883 -1;46139 -1;46958 -2;47099 -2;47192 -1;47226 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14393 B16512.133;23446 B16512.68;24111 B16512.69;31972 B16512.70;34628 B16512.71;31972 B16512.72;34628 B16512.73;40256 B16512.74;40858 B16512.75;31989 B16512.76;34634 B16512.77;40259 B16512.78;40860 B16512.79;40259 B16512.80;40860 B16512.81;44711 B16512.82;44774 B16512.83;44082 B16512.84;45082 B16512.85;45833 B16512.86;46136 B16512.87;45833 B16512.88;46136 B16512.89;46956 B16512.90;47097 B16512.91;45883 B16512.92;46139 B16512.93;46958 B16512.94;47099 B16512.95;46958 B16512.96;47099 B16512.97;47192 B16512.98;47226 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-64075) 67108864, degreeTerms% "14389 1;14393 -1;23446 -1;24111 -1;31972 -2;34628 -2;40256 -1;40858 -1;31989 -1;34634 -1;40259 -2;40860 -2;44711 -1;44774 -1;44082 -1;45082 -1;45833 -2;46136 -2;46956 -1;47097 -1;45883 -1;46139 -1;46958 -2;47099 -2;47192 -1;47226 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-129165) 67108864, degreeTerms% "14389 1;14392 -1;30375 -1;31972 -2;34628 -1;37511 -1;40256 -2;40858 -1;37529 -1;40259 -2;40860 -1;42895 -1;44711 -2;44774 -1;40466 -1;45833 -2;46136 -1;43087 -1;46956 -2;47097 -1;43094 -1;46958 -2;47099 -1;43526 -1;47192 -2;47226 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14392 B16512.131;30375 B16512.116;31972 B16512.70;31972 B16512.101;34628 B16512.71;37511 B16512.117;40256 B16512.74;40256 B16512.103;40858 B16512.75;37529 B16512.118;40259 B16512.78;40259 B16512.105;40860 B16512.79;42895 B16512.119;44711 B16512.82;44711 B16512.107;44774 B16512.83;40466 B16512.120;45833 B16512.86;45833 B16512.109;46136 B16512.87;43087 B16512.121;46956 B16512.90;46956 B16512.111;47097 B16512.91;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B16512.95;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-129165) 67108864, degreeTerms% "14389 1;14392 -1;30375 -1;31972 -2;34628 -1;37511 -1;40256 -2;40858 -1;37529 -1;40259 -2;40860 -1;42895 -1;44711 -2;44774 -1;40466 -1;45833 -2;46136 -1;43087 -1;46956 -2;47097 -1;43094 -1;46958 -2;47099 -1;43526 -1;47192 -2;47226 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows16576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (13253) 67108864, degreeTerms% "14389 1;14391 -1;30396 -1;31989 -2;34634 -1;37529 -2;40259 -4;40860 -2;42895 -1;44711 -2;44774 -1;40498 -1;45883 -2;46139 -1;43094 -2;46958 -4;47099 -2;43526 -1;47192 -2;47226 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14391 B16512.67;30396 B16512.132;31989 B16512.76;31989 B16512.104;34634 B16512.77;37529 B16512.118;40259 B16512.78;40259 B16512.105;40860 B16512.79;37529 B16512.126;40259 B16512.80;40259 B16512.106;40860 B16512.81;42895 B16512.119;44711 B16512.82;44711 B16512.107;44774 B16512.83;40498 B16512.130;45883 B16512.92;45883 B16512.112;46139 B16512.93;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B16512.95;43094 B16512.128;46958 B16512.96;46958 B16512.114;47099 B16512.97;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-726075) 67108864, degreeTerms% "14389 1;14390 -1;38019 -1;44082 -2;45082 -1;40466 -2;45833 -4;46136 -2;43087 -1;46956 -2;47097 -1;40498 -1;45883 -2;46139 -1;43094 -2;46958 -4;47099 -2;43526 -1;47192 -2;47226 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14390 B16512.67;38019 B16512.129;44082 B16512.84;44082 B16512.108;45082 B16512.85;40466 B16512.120;45833 B16512.86;45833 B16512.109;46136 B16512.87;40466 B16512.127;45833 B16512.88;45833 B16512.110;46136 B16512.89;43087 B16512.121;46956 B16512.90;46956 B16512.111;47097 B16512.91;40498 B16512.130;45883 B16512.92;45883 B16512.112;46139 B16512.93;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B16512.95;43094 B16512.128;46958 B16512.96;46958 B16512.114;47099 B16512.97;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-507433) 67108864, degreeTerms% "14394 1;14398 -1;23447 -1;24112 -1;31973 -1;34629 -1;31978 -2;34631 -2;40257 -2;40859 -2;40261 -1;40862 -1;44712 -1;44775 -1;44083 -1;45083 -1;45834 -1;46137 -1;45844 -2;46138 -2;46957 -2;47098 -2;46959 -1;47100 -1;47193 -1;47227 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14398 B16512.133;23447 B16512.68;24112 B16512.69;31973 B16512.70;34629 B16512.71;31978 B16512.72;34631 B16512.73;40257 B16512.74;40859 B16512.75;31978 B16512.76;34631 B16512.77;40257 B16512.78;40859 B16512.79;40261 B16512.80;40862 B16512.81;44712 B16512.82;44775 B16512.83;44083 B16512.84;45083 B16512.85;45834 B16512.86;46137 B16512.87;45844 B16512.88;46138 B16512.89;46957 B16512.90;47098 B16512.91;45844 B16512.92;46138 B16512.93;46957 B16512.94;47098 B16512.95;46959 B16512.96;47100 B16512.97;47193 B16512.98;47227 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-507433) 67108864, degreeTerms% "14394 1;14398 -1;23447 -1;24112 -1;31973 -1;34629 -1;31978 -2;34631 -2;40257 -2;40859 -2;40261 -1;40862 -1;44712 -1;44775 -1;44083 -1;45083 -1;45834 -1;46137 -1;45844 -2;46138 -2;46957 -2;47098 -2;46959 -1;47100 -1;47193 -1;47227 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-158489) 33554432, degreeTerms% "14394 1;14397 -1;30376 -1;31973 -2;34629 -1;37513 -2;40257 -4;40859 -2;42896 -1;44712 -2;44775 -1;40467 -1;45834 -2;46137 -1;43088 -2;46957 -4;47098 -2;43527 -1;47193 -2;47227 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14397 B16512.67;30376 B16512.116;31973 B16512.70;31973 B16512.101;34629 B16512.71;37513 B16512.117;40257 B16512.74;40257 B16512.103;40859 B16512.75;37513 B16512.118;40257 B16512.78;40257 B16512.105;40859 B16512.79;42896 B16512.119;44712 B16512.82;44712 B16512.107;44775 B16512.83;40467 B16512.120;45834 B16512.86;45834 B16512.109;46137 B16512.87;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;43088 B16512.122;46957 B16512.94;46957 B16512.113;47098 B16512.95;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (140857) 33554432, degreeTerms% "14394 1;14396 -1;30381 -1;31978 -2;34631 -1;37513 -1;40257 -2;40859 -1;37531 -1;40261 -2;40862 -1;42896 -1;44712 -2;44775 -1;40472 -1;45844 -2;46138 -1;43088 -1;46957 -2;47098 -1;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14396 B16512.124;30381 B16512.125;31978 B16512.72;31978 B16512.102;34631 B16512.73;37513 B16512.117;40257 B16512.74;40257 B16512.103;40859 B16512.75;37531 B16512.126;40261 B16512.80;40261 B16512.106;40862 B16512.81;42896 B16512.119;44712 B16512.82;44712 B16512.107;44775 B16512.83;40472 B16512.127;45844 B16512.88;45844 B16512.110;46138 B16512.89;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;43097 B16512.128;46959 B16512.96;46959 B16512.114;47100 B16512.97;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (140857) 33554432, degreeTerms% "14394 1;14396 -1;30381 -1;31978 -2;34631 -1;37513 -1;40257 -2;40859 -1;37531 -1;40261 -2;40862 -1;42896 -1;44712 -2;44775 -1;40472 -1;45844 -2;46138 -1;43088 -1;46957 -2;47098 -1;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1035623) 67108864, degreeTerms% "14394 1;14395 -1;38020 -1;44083 -2;45083 -1;40467 -1;45834 -2;46137 -1;40472 -2;45844 -4;46138 -2;43088 -2;46957 -4;47098 -2;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14395 B16512.67;38020 B16512.129;44083 B16512.84;44083 B16512.108;45083 B16512.85;40467 B16512.120;45834 B16512.86;45834 B16512.109;46137 B16512.87;40472 B16512.127;45844 B16512.88;45844 B16512.110;46138 B16512.89;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;40472 B16512.130;45844 B16512.92;45844 B16512.112;46138 B16512.93;43088 B16512.122;46957 B16512.94;46957 B16512.113;47098 B16512.95;43097 B16512.128;46959 B16512.96;46959 B16512.114;47100 B16512.97;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1159751) 33554432, degreeTerms% "14399 1;14402 -1;23448 -1;24113 -1;31990 -3;34635 -3;40265 -3;40864 -3;44717 -1;44777 -1;44114 -1;45084 -1;46040 -3;46140 -3;46960 -3;47101 -3;47194 -1;47228 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14402 B16512.165;23448 B16512.166;24113 B16512.167;31990 B16512.168;34635 B16512.169;31990 B16512.170;34635 B16512.171;40265 B16512.172;40864 B16512.173;31990 B16512.174;34635 B16512.175;40265 B16512.176;40864 B16512.177;40265 B16512.178;40864 B16512.179;44717 B16512.180;44777 B16512.181;44114 B16512.182;45084 B16512.183;46040 B16512.184;46140 B16512.185;46040 B16512.186;46140 B16512.187;46960 B16512.188;47101 B16512.189;46040 B16512.190;46140 B16512.191;46960 B16512.192;47101 B16512.193;46960 B16512.194;47101 B16512.195;47194 B16512.196;47228 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1159751) 33554432, degreeTerms% "14399 1;14402 -1;23448 -1;24113 -1;31990 -3;34635 -3;40265 -3;40864 -3;44717 -1;44777 -1;44114 -1;45084 -1;46040 -3;46140 -3;46960 -3;47101 -3;47194 -1;47228 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;46040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14401 B16512.198;30850 B16512.199;31990 B16512.168;31990 B16512.200;34635 B16512.169;39801 B16512.201;40265 B16512.172;40265 B16512.202;40864 B16512.173;39801 B16512.203;40265 B16512.176;40265 B16512.204;40864 B16512.177;44573 B16512.205;44717 B16512.180;44717 B16512.206;44777 B16512.181;44509 B16512.207;46040 B16512.184;46040 B16512.208;46140 B16512.185;46856 B16512.209;46960 B16512.188;46960 B16512.210;47101 B16512.189;46856 B16512.211;46960 B16512.192;46960 B16512.212;47101 B16512.193;47163 B16512.213;47194 B16512.196;47194 B16512.214;47228 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;46040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;46040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1254879) 33554432, degreeTerms% "14399 1;14400 -1;43669 -1;44114 -2;45084 -1;44509 -3;46040 -6;46140 -3;46856 -3;46960 -6;47101 -3;47163 -1;47194 -2;47228 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14400 B16512.215;43669 B16512.216;44114 B16512.182;44114 B16512.217;45084 B16512.183;44509 B16512.207;46040 B16512.184;46040 B16512.208;46140 B16512.185;44509 B16512.218;46040 B16512.186;46040 B16512.219;46140 B16512.187;46856 B16512.209;46960 B16512.188;46960 B16512.210;47101 B16512.189;44509 B16512.220;46040 B16512.190;46040 B16512.221;46140 B16512.191;46856 B16512.211;46960 B16512.192;46960 B16512.212;47101 B16512.193;46856 B16512.222;46960 B16512.194;46960 B16512.223;47101 B16512.195;47163 B16512.213;47194 B16512.196;47194 B16512.214;47228 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-246249) 8388608, degreeTerms% "14403 1;14408 -1;23449 -1;24114 -1;31991 -1;34636 -1;31992 -2;34637 -2;40266 -2;40865 -2;40267 -1;40866 -1;44718 -1;44778 -1;44115 -1;45086 -1;46042 -1;46142 -1;46043 -2;46143 -2;46962 -2;47103 -2;46963 -1;47104 -1;47196 -1;47230 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14408 B16512.215;23449 B16512.166;24114 B16512.167;31991 B16512.168;34636 B16512.169;31992 B16512.170;34637 B16512.171;40266 B16512.172;40865 B16512.173;31992 B16512.174;34637 B16512.175;40266 B16512.176;40865 B16512.177;40267 B16512.178;40866 B16512.179;44718 B16512.180;44778 B16512.181;44115 B16512.182;45086 B16512.183;46042 B16512.184;46142 B16512.185;46043 B16512.186;46143 B16512.187;46962 B16512.188;47103 B16512.189;46043 B16512.190;46143 B16512.191;46962 B16512.192;47103 B16512.193;46963 B16512.194;47104 B16512.195;47196 B16512.196;47230 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2894899) 67108864, degreeTerms% "14403 1;14407 -1;23452 -1;24114 -1;31995 -1;34636 -1;31996 -2;34637 -2;40270 -2;40865 -2;40271 -1;40866 -1;44721 -1;44778 -1;44119 -1;45086 -1;46045 -1;46142 -1;46046 -2;46143 -2;46965 -2;47103 -2;46966 -1;47104 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14407 B16512.215;23452 B16512.224;24114 B16512.167;31995 B16512.200;34636 B16512.169;31996 B16512.225;34637 B16512.171;40270 B16512.202;40865 B16512.173;31996 B16512.226;34637 B16512.175;40270 B16512.204;40865 B16512.177;40271 B16512.227;40866 B16512.179;44721 B16512.206;44778 B16512.181;44119 B16512.217;45086 B16512.183;46045 B16512.208;46142 B16512.185;46046 B16512.219;46143 B16512.187;46965 B16512.210;47103 B16512.189;46046 B16512.221;46143 B16512.191;46965 B16512.212;47103 B16512.193;46966 B16512.223;47104 B16512.195;47198 B16512.214;47230 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1969207) 67108864, degreeTerms% "14403 1;14406 -1;30831 -1;31991 -1;31995 -1;34636 -1;39802 -2;40266 -2;40270 -2;40865 -2;44574 -1;44718 -1;44721 -1;44778 -1;44479 -1;46042 -1;46045 -1;46142 -1;46857 -2;46962 -2;46965 -2;47103 -2;47164 -1;47196 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14406 B16512.215;30831 B16512.199;31991 B16512.168;31995 B16512.200;34636 B16512.169;39802 B16512.201;40266 B16512.172;40270 B16512.202;40865 B16512.173;39802 B16512.203;40266 B16512.176;40270 B16512.204;40865 B16512.177;44574 B16512.205;44718 B16512.180;44721 B16512.206;44778 B16512.181;44479 B16512.207;46042 B16512.184;46045 B16512.208;46142 B16512.185;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B16512.189;46857 B16512.211;46962 B16512.192;46965 B16512.212;47103 B16512.193;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1305135) 67108864, degreeTerms% "14403 1;14405 -1;30851 -1;31992 -1;31996 -1;34637 -1;39802 -1;40266 -1;40270 -1;40865 -1;39803 -1;40267 -1;40271 -1;40866 -1;44574 -1;44718 -1;44721 -1;44778 -1;44510 -1;46043 -1;46046 -1;46143 -1;46857 -1;46962 -1;46965 -1;47103 -1;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14405 B16512.228;30851 B16512.229;31992 B16512.170;31996 B16512.225;34637 B16512.171;39802 B16512.201;40266 B16512.172;40270 B16512.202;40865 B16512.173;39803 B16512.230;40267 B16512.178;40271 B16512.227;40866 B16512.179;44574 B16512.205;44718 B16512.180;44721 B16512.206;44778 B16512.181;44510 B16512.218;46043 B16512.186;46046 B16512.219;46143 B16512.187;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B16512.189;46858 B16512.222;46963 B16512.194;46966 B16512.223;47104 B16512.195;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1305135) 67108864, degreeTerms% "14403 1;14405 -1;30851 -1;31992 -1;31996 -1;34637 -1;39802 -1;40266 -1;40270 -1;40865 -1;39803 -1;40267 -1;40271 -1;40866 -1;44574 -1;44718 -1;44721 -1;44778 -1;44510 -1;46043 -1;46046 -1;46143 -1;46857 -1;46962 -1;46965 -1;47103 -1;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-252971) 8388608, degreeTerms% "14403 1;14404 -1;43670 -1;44115 -1;44119 -1;45086 -1;44479 -1;46042 -1;46045 -1;46142 -1;44510 -2;46043 -2;46046 -2;46143 -2;46857 -2;46962 -2;46965 -2;47103 -2;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14404 B16512.215;43670 B16512.216;44115 B16512.182;44119 B16512.217;45086 B16512.183;44479 B16512.207;46042 B16512.184;46045 B16512.208;46142 B16512.185;44510 B16512.218;46043 B16512.186;46046 B16512.219;46143 B16512.187;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B16512.189;44510 B16512.220;46043 B16512.190;46046 B16512.221;46143 B16512.191;46857 B16512.211;46962 B16512.192;46965 B16512.212;47103 B16512.193;46858 B16512.222;46963 B16512.194;46966 B16512.223;47104 B16512.195;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-99007) 67108864, degreeTerms% "14409 1;14413 -1;23450 -1;24115 -1;31994 -3;34639 -3;40269 -3;40867 -3;44720 -1;44779 -1;44107 -1;45085 -1;46044 -3;46144 -3;46964 -3;47105 -3;47197 -1;47231 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14413 B16512.215;23450 B16512.166;24115 B16512.167;31994 B16512.168;34639 B16512.169;31994 B16512.170;34639 B16512.171;40269 B16512.172;40867 B16512.173;31994 B16512.174;34639 B16512.175;40269 B16512.176;40867 B16512.177;40269 B16512.178;40867 B16512.179;44720 B16512.180;44779 B16512.181;44107 B16512.182;45085 B16512.183;46044 B16512.184;46144 B16512.185;46044 B16512.186;46144 B16512.187;46964 B16512.188;47105 B16512.189;46044 B16512.190;46144 B16512.191;46964 B16512.192;47105 B16512.193;46964 B16512.194;47105 B16512.195;47197 B16512.196;47231 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-839471) 67108864, degreeTerms% "14409 1;14412 -1;23453 -1;24115 -1;31997 -3;34639 -3;40272 -3;40867 -3;44722 -1;44779 -1;44117 -1;45085 -1;46047 -3;46144 -3;46967 -3;47105 -3;47199 -1;47231 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14412 B16512.215;23453 B16512.224;24115 B16512.167;31997 B16512.200;34639 B16512.169;31997 B16512.225;34639 B16512.171;40272 B16512.202;40867 B16512.173;31997 B16512.226;34639 B16512.175;40272 B16512.204;40867 B16512.177;40272 B16512.227;40867 B16512.179;44722 B16512.206;44779 B16512.181;44117 B16512.217;45085 B16512.183;46047 B16512.208;46144 B16512.185;46047 B16512.219;46144 B16512.187;46967 B16512.210;47105 B16512.189;46047 B16512.221;46144 B16512.191;46967 B16512.212;47105 B16512.193;46967 B16512.223;47105 B16512.195;47199 B16512.214;47231 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;14411 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;44720 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;47105 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14411 B16512.198;30852 B16512.199;31994 B16512.168;31997 B16512.200;34639 B16512.169;39804 B16512.201;40269 B16512.172;40272 B16512.202;40867 B16512.173;39804 B16512.203;40269 B16512.176;40272 B16512.204;40867 B16512.177;44575 B16512.205;44720 B16512.180;44722 B16512.206;44779 B16512.181;44501 B16512.207;46044 B16512.184;46047 B16512.208;46144 B16512.185;46859 B16512.209;46964 B16512.188;46967 B16512.210;47105 B16512.189;46859 B16512.211;46964 B16512.192;46967 B16512.212;47105 B16512.193;47165 B16512.213;47197 B16512.196;47199 B16512.214;47231 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;14411 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;44720 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;47105 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;14411 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;44720 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;47105 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-938087) 67108864, degreeTerms% "14409 1;14410 -1;43661 -1;44107 -1;44117 -1;45085 -1;44501 -3;46044 -3;46047 -3;46144 -3;46859 -3;46964 -3;46967 -3;47105 -3;47165 -1;47197 -1;47199 -1;47231 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14410 B16512.215;43661 B16512.216;44107 B16512.182;44117 B16512.217;45085 B16512.183;44501 B16512.207;46044 B16512.184;46047 B16512.208;46144 B16512.185;44501 B16512.218;46044 B16512.186;46047 B16512.219;46144 B16512.187;46859 B16512.209;46964 B16512.188;46967 B16512.210;47105 B16512.189;44501 B16512.220;46044 B16512.190;46047 B16512.221;46144 B16512.191;46859 B16512.211;46964 B16512.192;46967 B16512.212;47105 B16512.193;46859 B16512.222;46964 B16512.194;46967 B16512.223;47105 B16512.195;47165 B16512.213;47197 B16512.196;47199 B16512.214;47231 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-599955) 33554432, degreeTerms% "14414 1;14418 -1;23454 -1;24116 -1;31998 -2;34640 -2;40273 -1;40868 -1;32000 -1;34642 -1;40274 -2;40869 -2;44723 -1;44780 -1;44120 -1;45088 -1;46050 -2;46147 -2;46970 -1;47108 -1;46051 -1;46148 -1;46971 -2;47109 -2;47202 -1;47234 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14418 B16512.165;23454 B16512.166;24116 B16512.167;31998 B16512.168;34640 B16512.169;31998 B16512.170;34640 B16512.171;40273 B16512.172;40868 B16512.173;32000 B16512.174;34642 B16512.175;40274 B16512.176;40869 B16512.177;40274 B16512.178;40869 B16512.179;44723 B16512.180;44780 B16512.181;44120 B16512.182;45088 B16512.183;46050 B16512.184;46147 B16512.185;46050 B16512.186;46147 B16512.187;46970 B16512.188;47108 B16512.189;46051 B16512.190;46148 B16512.191;46971 B16512.192;47109 B16512.193;46971 B16512.194;47109 B16512.195;47202 B16512.196;47234 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-599955) 33554432, degreeTerms% "14414 1;14418 -1;23454 -1;24116 -1;31998 -2;34640 -2;40273 -1;40868 -1;32000 -1;34642 -1;40274 -2;40869 -2;44723 -1;44780 -1;44120 -1;45088 -1;46050 -2;46147 -2;46970 -1;47108 -1;46051 -1;46148 -1;46971 -2;47109 -2;47202 -1;47234 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-29623) 2097152, degreeTerms% "14414 1;14417 -1;30840 -1;31998 -2;34640 -1;39805 -1;40273 -2;40868 -1;39806 -1;40274 -2;40869 -1;44576 -1;44723 -2;44780 -1;44488 -1;46050 -2;46147 -1;46862 -1;46970 -2;47108 -1;46863 -1;46971 -2;47109 -1;47168 -1;47202 -2;47234 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14417 B16512.231;30840 B16512.199;31998 B16512.168;31998 B16512.200;34640 B16512.169;39805 B16512.201;40273 B16512.172;40273 B16512.202;40868 B16512.173;39806 B16512.203;40274 B16512.176;40274 B16512.204;40869 B16512.177;44576 B16512.205;44723 B16512.180;44723 B16512.206;44780 B16512.181;44488 B16512.207;46050 B16512.184;46050 B16512.208;46147 B16512.185;46862 B16512.209;46970 B16512.188;46970 B16512.210;47108 B16512.189;46863 B16512.211;46971 B16512.192;46971 B16512.212;47109 B16512.193;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-29623) 2097152, degreeTerms% "14414 1;14417 -1;30840 -1;31998 -2;34640 -1;39805 -1;40273 -2;40868 -1;39806 -1;40274 -2;40869 -1;44576 -1;44723 -2;44780 -1;44488 -1;46050 -2;46147 -1;46862 -1;46970 -2;47108 -1;46863 -1;46971 -2;47109 -1;47168 -1;47202 -2;47234 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-984899) 33554432, degreeTerms% "14414 1;14416 -1;30853 -1;32000 -2;34642 -1;39806 -2;40274 -4;40869 -2;44576 -1;44723 -2;44780 -1;44511 -1;46051 -2;46148 -1;46863 -2;46971 -4;47109 -2;47168 -1;47202 -2;47234 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14416 B16512.215;30853 B16512.232;32000 B16512.174;32000 B16512.226;34642 B16512.175;39806 B16512.203;40274 B16512.176;40274 B16512.204;40869 B16512.177;39806 B16512.230;40274 B16512.178;40274 B16512.227;40869 B16512.179;44576 B16512.205;44723 B16512.180;44723 B16512.206;44780 B16512.181;44511 B16512.220;46051 B16512.190;46051 B16512.221;46148 B16512.191;46863 B16512.211;46971 B16512.192;46971 B16512.212;47109 B16512.193;46863 B16512.222;46971 B16512.194;46971 B16512.223;47109 B16512.195;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-960761) 67108864, degreeTerms% "14414 1;14415 -1;43671 -1;44120 -2;45088 -1;44488 -2;46050 -4;46147 -2;46862 -1;46970 -2;47108 -1;44511 -1;46051 -2;46148 -1;46863 -2;46971 -4;47109 -2;47168 -1;47202 -2;47234 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14415 B16512.215;43671 B16512.216;44120 B16512.182;44120 B16512.217;45088 B16512.183;44488 B16512.207;46050 B16512.184;46050 B16512.208;46147 B16512.185;44488 B16512.218;46050 B16512.186;46050 B16512.219;46147 B16512.187;46862 B16512.209;46970 B16512.188;46970 B16512.210;47108 B16512.189;44511 B16512.220;46051 B16512.190;46051 B16512.221;46148 B16512.191;46863 B16512.211;46971 B16512.192;46971 B16512.212;47109 B16512.193;46863 B16512.222;46971 B16512.194;46971 B16512.223;47109 B16512.195;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows16608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3109743) 33554432, degreeTerms% "14419 1;14424 -1;23455 -1;24117 -1;31990 -1;34643 -1;32001 -2;34654 -2;40276 -2;40870 -2;40290 -1;40881 -1;44725 -1;44781 -1;44121 -1;45097 -1;46040 -1;46161 -1;46062 -2;46171 -2;46983 -2;47122 -2;46997 -1;47136 -1;47203 -1;47235 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14424 B16512.215;23455 B16512.166;24117 B16512.167;31990 B16512.233;34643 B16512.169;32001 B16512.170;34654 B16512.171;40276 B16512.172;40870 B16512.173;32001 B16512.174;34654 B16512.175;40276 B16512.176;40870 B16512.177;40290 B16512.178;40881 B16512.179;44725 B16512.180;44781 B16512.181;44121 B16512.182;45097 B16512.183;46040 B16512.234;46161 B16512.185;46062 B16512.186;46171 B16512.187;46983 B16512.188;47122 B16512.189;46062 B16512.190;46171 B16512.191;46983 B16512.192;47122 B16512.193;46997 B16512.194;47136 B16512.195;47203 B16512.196;47235 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6004959) 67108864, degreeTerms% "14419 1;14423 -1;23473 -1;24117 -1;32017 -1;34643 -1;32021 -2;34654 -2;40314 -2;40870 -2;40323 -1;40881 -1;44747 -1;44781 -1;44142 -1;45097 -1;46070 -1;46161 -1;46075 -2;46171 -2;47014 -2;47122 -2;47024 -1;47136 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14423 B16512.215;23473 B16512.224;24117 B16512.167;32017 B16512.200;34643 B16512.169;32021 B16512.225;34654 B16512.171;40314 B16512.202;40870 B16512.173;32021 B16512.226;34654 B16512.175;40314 B16512.204;40870 B16512.177;40323 B16512.227;40881 B16512.179;44747 B16512.206;44781 B16512.181;44142 B16512.217;45097 B16512.183;46070 B16512.208;46161 B16512.185;46075 B16512.219;46171 B16512.187;47014 B16512.210;47122 B16512.189;46075 B16512.221;46171 B16512.191;47014 B16512.212;47122 B16512.193;47024 B16512.223;47136 B16512.195;47215 B16512.214;47235 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1440073) 33554432, degreeTerms% "14419 1;14422 -1;30827 -1;31990 -1;32017 -1;34643 -1;39808 -2;40276 -2;40314 -2;40870 -2;44578 -1;44725 -1;44747 -1;44781 -1;44472 -1;46040 -1;46070 -1;46161 -1;46864 -2;46983 -2;47014 -2;47122 -2;47169 -1;47203 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14422 B16512.215;30827 B16512.199;31990 B16512.233;32017 B16512.200;34643 B16512.169;39808 B16512.201;40276 B16512.172;40314 B16512.202;40870 B16512.173;39808 B16512.203;40276 B16512.176;40314 B16512.204;40870 B16512.177;44578 B16512.205;44725 B16512.180;44747 B16512.206;44781 B16512.181;44472 B16512.207;46040 B16512.234;46070 B16512.208;46161 B16512.185;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B16512.189;46864 B16512.211;46983 B16512.192;47014 B16512.212;47122 B16512.193;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2075425) 67108864, degreeTerms% "14419 1;14421 -1;30854 -1;32001 -1;32021 -1;34654 -1;39808 -1;40276 -1;40314 -1;40870 -1;39815 -1;40290 -1;40323 -1;40881 -1;44578 -1;44725 -1;44747 -1;44781 -1;44512 -1;46062 -1;46075 -1;46171 -1;46864 -1;46983 -1;47014 -1;47122 -1;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47203 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14421 B16512.228;30854 B16512.229;32001 B16512.170;32021 B16512.225;34654 B16512.171;39808 B16512.201;40276 B16512.172;40314 B16512.202;40870 B16512.173;39815 B16512.230;40290 B16512.178;40323 B16512.227;40881 B16512.179;44578 B16512.205;44725 B16512.180;44747 B16512.206;44781 B16512.181;44512 B16512.218;46062 B16512.186;46075 B16512.219;46171 B16512.187;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B16512.189;46872 B16512.222;46997 B16512.194;47024 B16512.223;47136 B16512.195;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2075425) 67108864, degreeTerms% "14419 1;14421 -1;30854 -1;32001 -1;32021 -1;34654 -1;39808 -1;40276 -1;40314 -1;40870 -1;39815 -1;40290 -1;40323 -1;40881 -1;44578 -1;44725 -1;44747 -1;44781 -1;44512 -1;46062 -1;46075 -1;46171 -1;46864 -1;46983 -1;47014 -1;47122 -1;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47203 -1;47215 -1;47235 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1023777) 16777216, degreeTerms% "14419 1;14420 -1;43672 -1;44121 -1;44142 -1;45097 -1;44472 -1;46040 -1;46070 -1;46161 -1;44512 -2;46062 -2;46075 -2;46171 -2;46864 -2;46983 -2;47014 -2;47122 -2;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47203 -1;47215 -1;47235 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14420 B16512.215;43672 B16512.216;44121 B16512.182;44142 B16512.217;45097 B16512.183;44472 B16512.207;46040 B16512.234;46070 B16512.208;46161 B16512.185;44512 B16512.218;46062 B16512.186;46075 B16512.219;46171 B16512.187;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B16512.189;44512 B16512.220;46062 B16512.190;46075 B16512.221;46171 B16512.191;46864 B16512.211;46983 B16512.192;47014 B16512.212;47122 B16512.193;46872 B16512.222;46997 B16512.194;47024 B16512.223;47136 B16512.195;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2331429) 67108864, degreeTerms% "14425 1;14430 -1;23456 -1;24118 -1;31992 -2;34644 -2;40277 -1;40871 -1;32002 -1;34655 -1;40278 -2;40872 -2;44726 -1;44782 -1;44122 -1;45098 -1;46043 -2;46162 -2;46984 -1;47123 -1;46063 -1;46172 -1;46985 -2;47124 -2;47204 -1;47236 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14430 B16512.215;23456 B16512.166;24118 B16512.167;31992 B16512.233;34644 B16512.169;31992 B16512.235;34644 B16512.171;40277 B16512.172;40871 B16512.173;32002 B16512.174;34655 B16512.175;40278 B16512.176;40872 B16512.177;40278 B16512.178;40872 B16512.179;44726 B16512.180;44782 B16512.181;44122 B16512.182;45098 B16512.183;46043 B16512.234;46162 B16512.185;46043 B16512.236;46162 B16512.187;46984 B16512.188;47123 B16512.189;46063 B16512.190;46172 B16512.191;46985 B16512.192;47124 B16512.193;46985 B16512.194;47124 B16512.195;47204 B16512.196;47236 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1461981) 33554432, degreeTerms% "14425 1;14429 -1;23474 -1;24118 -1;32018 -2;34644 -2;40315 -1;40871 -1;32022 -1;34655 -1;40316 -2;40872 -2;44748 -1;44782 -1;44143 -1;45098 -1;46071 -2;46162 -2;47015 -1;47123 -1;46076 -1;46172 -1;47016 -2;47124 -2;47216 -1;47236 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14429 B16512.215;23474 B16512.224;24118 B16512.167;32018 B16512.200;34644 B16512.169;32018 B16512.225;34644 B16512.171;40315 B16512.202;40871 B16512.173;32022 B16512.226;34655 B16512.175;40316 B16512.204;40872 B16512.177;40316 B16512.227;40872 B16512.179;44748 B16512.206;44782 B16512.181;44143 B16512.217;45098 B16512.183;46071 B16512.208;46162 B16512.185;46071 B16512.219;46162 B16512.187;47015 B16512.210;47123 B16512.189;46076 B16512.221;46172 B16512.191;47016 B16512.212;47124 B16512.193;47016 B16512.223;47124 B16512.195;47216 B16512.214;47236 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1944383) 67108864, degreeTerms% "14425 1;14428 -1;30832 -1;31992 -1;32018 -1;34644 -1;39809 -1;40277 -1;40315 -1;40871 -1;39810 -1;40278 -1;40316 -1;40872 -1;44579 -1;44726 -1;44748 -1;44782 -1;44480 -1;46043 -1;46071 -1;46162 -1;46865 -1;46984 -1;47015 -1;47123 -1;46866 -1;46985 -1;47016 -1;47124 -1;47170 -1;47204 -1;47216 -1;47236 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14428 B16512.231;30832 B16512.199;31992 B16512.233;32018 B16512.200;34644 B16512.169;39809 B16512.201;40277 B16512.172;40315 B16512.202;40871 B16512.173;39810 B16512.203;40278 B16512.176;40316 B16512.204;40872 B16512.177;44579 B16512.205;44726 B16512.180;44748 B16512.206;44782 B16512.181;44480 B16512.207;46043 B16512.234;46071 B16512.208;46162 B16512.185;46865 B16512.209;46984 B16512.188;47015 B16512.210;47123 B16512.189;46866 B16512.211;46985 B16512.192;47016 B16512.212;47124 B16512.193;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1944383) 67108864, degreeTerms% "14425 1;14428 -1;30832 -1;31992 -1;32018 -1;34644 -1;39809 -1;40277 -1;40315 -1;40871 -1;39810 -1;40278 -1;40316 -1;40872 -1;44579 -1;44726 -1;44748 -1;44782 -1;44480 -1;46043 -1;46071 -1;46162 -1;46865 -1;46984 -1;47015 -1;47123 -1;46866 -1;46985 -1;47016 -1;47124 -1;47170 -1;47204 -1;47216 -1;47236 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2887161) 67108864, degreeTerms% "14425 1;14427 -1;30855 -1;32002 -1;32022 -1;34655 -1;39810 -2;40278 -2;40316 -2;40872 -2;44579 -1;44726 -1;44748 -1;44782 -1;44513 -1;46063 -1;46076 -1;46172 -1;46866 -2;46985 -2;47016 -2;47124 -2;47170 -1;47204 -1;47216 -1;47236 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14427 B16512.215;30855 B16512.232;32002 B16512.174;32022 B16512.226;34655 B16512.175;39810 B16512.203;40278 B16512.176;40316 B16512.204;40872 B16512.177;39810 B16512.230;40278 B16512.178;40316 B16512.227;40872 B16512.179;44579 B16512.205;44726 B16512.180;44748 B16512.206;44782 B16512.181;44513 B16512.220;46063 B16512.190;46076 B16512.221;46172 B16512.191;46866 B16512.211;46985 B16512.192;47016 B16512.212;47124 B16512.193;46866 B16512.222;46985 B16512.194;47016 B16512.223;47124 B16512.195;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2061721) 67108864, degreeTerms% "14425 1;14426 -1;43673 -1;44122 -1;44143 -1;45098 -1;44480 -2;46043 -2;46071 -2;46162 -2;46865 -1;46984 -1;47015 -1;47123 -1;44513 -1;46063 -1;46076 -1;46172 -1;46866 -2;46985 -2;47016 -2;47124 -2;47170 -1;47204 -1;47216 -1;47236 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14426 B16512.215;43673 B16512.216;44122 B16512.182;44143 B16512.217;45098 B16512.183;44480 B16512.207;46043 B16512.234;46071 B16512.208;46162 B16512.185;44480 B16512.218;46043 B16512.236;46071 B16512.219;46162 B16512.187;46865 B16512.209;46984 B16512.188;47015 B16512.210;47123 B16512.189;44513 B16512.220;46063 B16512.190;46076 B16512.221;46172 B16512.191;46866 B16512.211;46985 B16512.192;47016 B16512.212;47124 B16512.193;46866 B16512.222;46985 B16512.194;47016 B16512.223;47124 B16512.195;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-80477) 8388608, degreeTerms% "14431 1;14436 -1;23457 -1;24119 -1;31993 -1;34646 -1;32003 -2;34657 -2;40280 -2;40873 -2;40292 -1;40883 -1;44728 -1;44783 -1;44108 -1;45090 -1;46041 -1;46163 -1;46053 -2;46173 -2;46986 -2;47125 -2;46998 -1;47137 -1;47205 -1;47237 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14436 B16512.215;23457 B16512.166;24119 B16512.167;31993 B16512.233;34646 B16512.169;32003 B16512.235;34657 B16512.171;40280 B16512.172;40873 B16512.173;32003 B16512.237;34657 B16512.175;40280 B16512.176;40873 B16512.177;40292 B16512.178;40883 B16512.179;44728 B16512.180;44783 B16512.181;44108 B16512.182;45090 B16512.183;46041 B16512.234;46163 B16512.185;46053 B16512.236;46173 B16512.187;46986 B16512.188;47125 B16512.189;46053 B16512.238;46173 B16512.191;46986 B16512.192;47125 B16512.193;46998 B16512.194;47137 B16512.195;47205 B16512.196;47237 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-569657) 67108864, degreeTerms% "14431 1;14435 -1;23475 -1;24119 -1;32019 -1;34646 -1;32023 -2;34657 -2;40317 -2;40873 -2;40324 -1;40883 -1;44749 -1;44783 -1;44137 -1;45090 -1;46072 -1;46163 -1;46077 -2;46173 -2;47017 -2;47125 -2;47025 -1;47137 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14435 B16512.215;23475 B16512.224;24119 B16512.167;32019 B16512.200;34646 B16512.169;32023 B16512.225;34657 B16512.171;40317 B16512.202;40873 B16512.173;32023 B16512.226;34657 B16512.175;40317 B16512.204;40873 B16512.177;40324 B16512.227;40883 B16512.179;44749 B16512.206;44783 B16512.181;44137 B16512.217;45090 B16512.183;46072 B16512.208;46163 B16512.185;46077 B16512.219;46173 B16512.187;47017 B16512.210;47125 B16512.189;46077 B16512.221;46173 B16512.191;47017 B16512.212;47125 B16512.193;47025 B16512.223;47137 B16512.195;47217 B16512.214;47237 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-451673) 67108864, degreeTerms% "14431 1;14434 -1;30833 -1;31993 -1;32019 -1;34646 -1;39811 -2;40280 -2;40317 -2;40873 -2;44580 -1;44728 -1;44749 -1;44783 -1;44476 -1;46041 -1;46072 -1;46163 -1;46867 -2;46986 -2;47017 -2;47125 -2;47171 -1;47205 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14434 B16512.215;30833 B16512.199;31993 B16512.233;32019 B16512.200;34646 B16512.169;39811 B16512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39811 B16512.203;40280 B16512.176;40317 B16512.204;40873 B16512.177;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B16512.181;44476 B16512.207;46041 B16512.234;46072 B16512.208;46163 B16512.185;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B16512.189;46867 B16512.211;46986 B16512.192;47017 B16512.212;47125 B16512.193;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-474865) 33554432, degreeTerms% "14431 1;14433 -1;30856 -1;32003 -1;32023 -1;34657 -1;39811 -1;40280 -1;40317 -1;40873 -1;39816 -1;40292 -1;40324 -1;40883 -1;44580 -1;44728 -1;44749 -1;44783 -1;44502 -1;46053 -1;46077 -1;46173 -1;46867 -1;46986 -1;47017 -1;47125 -1;46873 -1;46998 -1;47025 -1;47137 -1;47171 -1;47205 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14433 B16512.228;30856 B16512.229;32003 B16512.235;32023 B16512.225;34657 B16512.171;39811 B16512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39816 B16512.230;40292 B16512.178;40324 B16512.227;40883 B16512.179;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B16512.181;44502 B16512.218;46053 B16512.236;46077 B16512.219;46173 B16512.187;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B16512.189;46873 B16512.222;46998 B16512.194;47025 B16512.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16624
end

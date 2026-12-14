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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14784
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P052
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-350603) 16777216, degreeTerms% "12566 1;12572 -1;22198 -1;23678 -1;25380 -1;32672 -1;28296 -1;32693 -1;32702 -1;38743 -1;28552 -1;33361 -1;35258 -1;39222 -1;38317 -1;39246 -1;43941 -1;44208 -1;32155 -1;43857 -1;35274 -1;43965 -1;38338 -1;43970 -1;39252 -1;44227 -1;40954 -1;45122 -1;41546 -1;45241 -1;45169 -1;45252 -1;45259 -1;45292 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12572 B14784.115;22198 B14784.67;23678 B14784.68;25380 B14784.69;32672 B14784.70;28296 B14784.71;32693 B14784.72;32702 B14784.73;38743 B14784.74;28552 B14784.75;33361 B14784.76;35258 B14784.77;39222 B14784.78;38317 B14784.79;39246 B14784.80;43941 B14784.81;44208 B14784.82;32155 B14784.83;43857 B14784.84;35274 B14784.85;43965 B14784.86;38338 B14784.87;43970 B14784.88;39252 B14784.89;44227 B14784.90;40954 B14784.145;45122 B14784.92;41546 B14784.93;45241 B14784.94;45169 B14784.95;45252 B14784.96;45259 B14784.97;45292 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-235761) 8388608, degreeTerms% "12566 1;12571 -1;22216 -1;23678 -1;28310 -1;32672 -1;25390 -1;32693 -1;32707 -1;38743 -1;28585 -1;33361 -1;38332 -1;39222 -1;35291 -1;39246 -1;43954 -1;44208 -1;32189 -1;43857 -1;38350 -1;43965 -1;35288 -1;43970 -1;39266 -1;44227 -1;40990 -1;45122 -1;45162 -1;45241 -1;41586 -1;45252 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12571 B14784.115;22216 B14784.130;23678 B14784.68;28310 B14784.100;32672 B14784.70;25390 B14784.131;32693 B14784.72;32707 B14784.102;38743 B14784.74;28585 B14784.117;33361 B14784.76;38332 B14784.104;39222 B14784.78;35291 B14784.119;39246 B14784.80;43954 B14784.106;44208 B14784.82;32189 B14784.125;43857 B14784.84;38350 B14784.108;43965 B14784.86;35288 B14784.127;43970 B14784.88;39266 B14784.110;44227 B14784.90;40990 B14784.121;45122 B14784.92;45162 B14784.112;45241 B14784.94;41586 B14784.148;45252 B14784.96;45261 B14784.114;45292 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1672483) 67108864, degreeTerms% "12566 1;12570 -1;22223 -1;25380 -1;28310 -1;32672 -1;23687 -1;32702 -1;32707 -1;38743 -1;32204 -1;35258 -1;38332 -1;39222 -1;43848 -1;43941 -1;43954 -1;44208 -1;28567 -1;35274 -1;38350 -1;43965 -1;33367 -1;39252 -1;39266 -1;44227 -1;40976 -1;41546 -1;45162 -1;45241 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12570 B14784.115;22223 B14784.99;25380 B14784.69;28310 B14784.100;32672 B14784.70;23687 B14784.101;32702 B14784.73;32707 B14784.102;38743 B14784.74;32204 B14784.103;35258 B14784.77;38332 B14784.104;39222 B14784.78;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;28567 B14784.107;35274 B14784.85;38350 B14784.108;43965 B14784.86;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B14784.94;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1030627) 67108864, degreeTerms% "12566 1;12569 -1;22225 -1;28296 -1;25390 -1;32693 -1;23687 -1;32702 -1;32707 -1;38743 -1;32209 -1;38317 -1;35291 -1;39246 -1;43848 -1;43941 -1;43954 -1;44208 -1;28573 -1;38338 -1;35288 -1;43970 -1;33367 -1;39252 -1;39266 -1;44227 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12569 B14784.115;22225 B14784.135;28296 B14784.71;25390 B14784.131;32693 B14784.72;23687 B14784.101;32702 B14784.73;32707 B14784.102;38743 B14784.74;32209 B14784.118;38317 B14784.79;35291 B14784.119;39246 B14784.80;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;28573 B14784.126;38338 B14784.87;35288 B14784.127;43970 B14784.88;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-498129) 33554432, degreeTerms% "12566 1;12568 -1;25861 -1;28552 -1;28585 -1;33361 -1;32204 -1;35258 -1;38332 -1;39222 -1;32209 -1;38317 -1;35291 -1;39246 -1;43848 -1;43941 -1;43954 -1;44208 -1;37205 -1;40954 -1;40990 -1;45122 -1;40976 -1;41546 -1;45162 -1;45241 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12568 B14784.115;25861 B14784.116;28552 B14784.75;28585 B14784.117;33361 B14784.76;32204 B14784.103;35258 B14784.77;38332 B14784.104;39222 B14784.78;32209 B14784.118;38317 B14784.79;35291 B14784.119;39246 B14784.80;43848 B14784.105;43941 B14784.81;43954 B14784.106;44208 B14784.82;37205 B14784.138;40954 B14784.145;40990 B14784.121;45122 B14784.92;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B14784.94;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12566 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-387125) 16777216, degreeTerms% "12566 1;12567 -1;25838 -1;32155 -1;32189 -1;43857 -1;28567 -1;35274 -1;38350 -1;43965 -1;28573 -1;38338 -1;35288 -1;43970 -1;33367 -1;39252 -1;39266 -1;44227 -1;37205 -1;40954 -1;40990 -1;45122 -1;40976 -1;41546 -1;45162 -1;45241 -1;40986 -1;45169 -1;41586 -1;45252 -1;45126 -1;45259 -1;45261 -1;45292 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12567 B14784.115;25838 B14784.124;32155 B14784.83;32189 B14784.125;43857 B14784.84;28567 B14784.107;35274 B14784.85;38350 B14784.108;43965 B14784.86;28573 B14784.126;38338 B14784.87;35288 B14784.127;43970 B14784.88;33367 B14784.109;39252 B14784.89;39266 B14784.110;44227 B14784.90;37205 B14784.138;40954 B14784.145;40990 B14784.121;45122 B14784.92;40976 B14784.111;41546 B14784.93;45162 B14784.112;45241 B14784.94;40986 B14784.142;45169 B14784.95;41586 B14784.148;45252 B14784.96;45126 B14784.143;45259 B14784.97;45261 B14784.114;45292 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1557185) 67108864, degreeTerms% "12573 1;12577 -1;22201 -1;23680 -1;25384 -1;32675 -2;28301 -1;32704 -1;38744 -1;28558 -1;33362 -1;35264 -1;39225 -2;38319 -1;43943 -1;44209 -1;32159 -1;43859 -1;35277 -1;43967 -2;38341 -1;39256 -1;44228 -1;40960 -1;45123 -1;41557 -1;45243 -2;45164 -1;45260 -1;45293 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12577 B14784.66;22201 B14784.67;23680 B14784.68;25384 B14784.69;32675 B14784.70;28301 B14784.71;32675 B14784.72;32704 B14784.73;38744 B14784.74;28558 B14784.75;33362 B14784.76;35264 B14784.77;39225 B14784.78;38319 B14784.79;39225 B14784.80;43943 B14784.81;44209 B14784.82;32159 B14784.83;43859 B14784.84;35277 B14784.85;43967 B14784.86;38341 B14784.87;43967 B14784.88;39256 B14784.89;44228 B14784.90;40960 B14784.91;45123 B14784.92;41557 B14784.93;45243 B14784.94;45164 B14784.95;45243 B14784.96;45260 B14784.97;45293 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1557185) 67108864, degreeTerms% "12573 1;12577 -1;22201 -1;23680 -1;28301 -1;32675 -2;25384 -1;32704 -1;38744 -1;28558 -1;33362 -1;38319 -1;39225 -2;35264 -1;43943 -1;44209 -1;32159 -1;43859 -1;38341 -1;43967 -2;35277 -1;39256 -1;44228 -1;40960 -1;45123 -1;45164 -1;45243 -2;41557 -1;45260 -1;45293 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12577 B14784.66;22201 B14784.67;23680 B14784.68;25384 B14784.69;32675 B14784.70;28301 B14784.71;32675 B14784.72;32704 B14784.73;38744 B14784.74;28558 B14784.75;33362 B14784.76;35264 B14784.77;39225 B14784.78;38319 B14784.79;39225 B14784.80;43943 B14784.81;44209 B14784.82;32159 B14784.83;43859 B14784.84;35277 B14784.85;43967 B14784.86;38341 B14784.87;43967 B14784.88;39256 B14784.89;44228 B14784.90;40960 B14784.91;45123 B14784.92;41557 B14784.93;45243 B14784.94;45164 B14784.95;45243 B14784.96;45260 B14784.97;45293 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2161867) 67108864, degreeTerms% "12573 1;12576 -1;22224 -1;25384 -1;28301 -1;32675 -1;23688 -1;32704 -2;38744 -1;32206 -1;35264 -1;38319 -1;39225 -1;43849 -1;43943 -2;44209 -1;28568 -1;35277 -1;38341 -1;43967 -1;33368 -1;39256 -2;44228 -1;40978 -1;41557 -1;45164 -1;45243 -1;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12576 B14784.66;22224 B14784.99;25384 B14784.69;28301 B14784.100;32675 B14784.70;23688 B14784.101;32704 B14784.73;32704 B14784.102;38744 B14784.74;32206 B14784.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;28568 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2161867) 67108864, degreeTerms% "12573 1;12576 -1;22224 -1;28301 -1;25384 -1;32675 -1;23688 -1;32704 -2;38744 -1;32206 -1;38319 -1;35264 -1;39225 -1;43849 -1;43943 -2;44209 -1;28568 -1;38341 -1;35277 -1;43967 -1;33368 -1;39256 -2;44228 -1;40978 -1;45164 -1;41557 -1;45243 -1;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12576 B14784.66;22224 B14784.99;25384 B14784.69;28301 B14784.100;32675 B14784.70;23688 B14784.101;32704 B14784.73;32704 B14784.102;38744 B14784.74;32206 B14784.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;28568 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6870125) 67108864, degreeTerms% "12573 1;12575 -1;25862 -1;28558 -2;33362 -1;32206 -2;35264 -2;38319 -2;39225 -2;43849 -1;43943 -2;44209 -1;37206 -1;40960 -2;45123 -1;40978 -2;41557 -2;45164 -2;45243 -2;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12575 B14784.115;25862 B14784.116;28558 B14784.75;28558 B14784.117;33362 B14784.76;32206 B14784.103;35264 B14784.77;38319 B14784.104;39225 B14784.78;32206 B14784.118;38319 B14784.79;35264 B14784.119;39225 B14784.80;43849 B14784.105;43943 B14784.81;43943 B14784.106;44209 B14784.82;37206 B14784.138;40960 B14784.91;40960 B14784.121;45123 B14784.92;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;40978 B14784.142;45164 B14784.95;41557 B14784.123;45243 B14784.96;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12573 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-56477) 2097152, degreeTerms% "12573 1;12574 -1;25839 -1;32159 -2;43859 -1;28568 -2;35277 -2;38341 -2;43967 -2;33368 -1;39256 -2;44228 -1;37206 -1;40960 -2;45123 -1;40978 -2;41557 -2;45164 -2;45243 -2;45127 -1;45260 -2;45293 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12574 B14784.115;25839 B14784.124;32159 B14784.83;32159 B14784.125;43859 B14784.84;28568 B14784.107;35277 B14784.85;38341 B14784.108;43967 B14784.86;28568 B14784.126;38341 B14784.87;35277 B14784.127;43967 B14784.88;33368 B14784.109;39256 B14784.89;39256 B14784.110;44228 B14784.90;37206 B14784.138;40960 B14784.91;40960 B14784.121;45123 B14784.92;40978 B14784.141;41557 B14784.93;45164 B14784.112;45243 B14784.94;40978 B14784.142;45164 B14784.95;41557 B14784.123;45243 B14784.96;45127 B14784.143;45260 B14784.97;45260 B14784.114;45293 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1269389) 67108864, degreeTerms% "12578 1;12581 -1;22203 -1;23683 -1;25382 -1;32677 -2;28302 -1;32697 -1;38745 -1;28554 -1;33363 -1;35260 -2;39226 -2;38323 -1;39251 -1;43945 -2;44214 -2;32162 -1;43851 -1;38333 -1;43958 -1;40957 -1;45124 -1;41550 -1;45245 -2;45165 -1;45255 -1;45294 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12581 B14784.140;22203 B14784.67;23683 B14784.68;25382 B14784.69;32677 B14784.70;28302 B14784.71;32697 B14784.72;32677 B14784.73;38745 B14784.74;28554 B14784.75;33363 B14784.76;35260 B14784.77;39226 B14784.78;38323 B14784.79;39251 B14784.80;43945 B14784.81;44214 B14784.82;32162 B14784.83;43851 B14784.84;35260 B14784.85;43945 B14784.86;38333 B14784.87;43958 B14784.88;39226 B14784.89;44214 B14784.90;40957 B14784.145;45124 B14784.92;41550 B14784.93;45245 B14784.94;45165 B14784.151;45255 B14784.96;45245 B14784.97;45294 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2394405) 67108864, degreeTerms% "12578 1;12580 -1;22219 -1;23683 -1;28302 -1;32677 -1;25391 -1;32697 -2;38745 -1;28576 -1;33363 -1;38333 -1;39226 -1;35290 -2;39251 -2;43958 -2;44214 -2;32194 -1;43851 -1;38323 -1;43945 -1;40988 -1;45124 -1;45165 -1;45245 -1;41587 -1;45255 -2;45294 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12580 B14784.140;22219 B14784.130;23683 B14784.68;28302 B14784.152;32677 B14784.70;25391 B14784.131;32697 B14784.72;32697 B14784.102;38745 B14784.74;28576 B14784.117;33363 B14784.76;38333 B14784.104;39226 B14784.78;35290 B14784.119;39251 B14784.80;43958 B14784.106;44214 B14784.82;32194 B14784.125;43851 B14784.84;38323 B14784.108;43945 B14784.86;35290 B14784.127;43958 B14784.88;39251 B14784.110;44214 B14784.90;40988 B14784.121;45124 B14784.92;45165 B14784.112;45245 B14784.94;41587 B14784.123;45255 B14784.96;45255 B14784.114;45294 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1269389) 67108864, degreeTerms% "12578 1;12581 -1;22203 -1;25382 -1;28302 -1;32677 -2;23683 -1;32697 -1;38745 -1;32162 -1;35260 -2;38333 -1;39226 -2;43851 -1;43945 -2;43958 -1;44214 -2;28554 -1;38323 -1;33363 -1;39251 -1;40957 -1;41550 -1;45165 -1;45245 -2;45124 -1;45255 -1;45294 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12581 B14784.140;22203 B14784.67;23683 B14784.68;25382 B14784.69;32677 B14784.70;28302 B14784.71;32697 B14784.72;32677 B14784.73;38745 B14784.74;28554 B14784.75;33363 B14784.76;35260 B14784.77;39226 B14784.78;38323 B14784.79;39251 B14784.80;43945 B14784.81;44214 B14784.82;32162 B14784.83;43851 B14784.84;35260 B14784.85;43945 B14784.86;38333 B14784.87;43958 B14784.88;39226 B14784.89;44214 B14784.90;40957 B14784.145;45124 B14784.92;41550 B14784.93;45245 B14784.94;45165 B14784.151;45255 B14784.96;45245 B14784.97;45294 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2394405) 67108864, degreeTerms% "12578 1;12580 -1;22219 -1;28302 -1;25391 -1;32697 -2;23683 -1;32677 -1;38745 -1;32194 -1;38323 -1;35290 -2;39251 -2;43851 -1;43945 -1;43958 -2;44214 -2;28576 -1;38333 -1;33363 -1;39226 -1;40988 -1;45165 -1;41587 -1;45255 -2;45124 -1;45245 -1;45294 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12580 B14784.140;22219 B14784.130;23683 B14784.68;28302 B14784.152;32677 B14784.70;25391 B14784.131;32697 B14784.72;32697 B14784.102;38745 B14784.74;28576 B14784.117;33363 B14784.76;38333 B14784.104;39226 B14784.78;35290 B14784.119;39251 B14784.80;43958 B14784.106;44214 B14784.82;32194 B14784.125;43851 B14784.84;38323 B14784.108;43945 B14784.86;35290 B14784.127;43958 B14784.88;39251 B14784.110;44214 B14784.90;40988 B14784.121;45124 B14784.92;45165 B14784.112;45245 B14784.94;41587 B14784.123;45255 B14784.96;45255 B14784.114;45294 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-327197) 33554432, degreeTerms% "12578 1;12579 -1;25843 -1;28554 -1;28576 -1;33363 -1;32162 -1;35260 -1;38333 -1;39226 -1;32194 -1;38323 -1;35290 -1;39251 -1;43851 -1;43945 -1;43958 -1;44214 -1;37208 -1;40957 -2;40988 -2;45124 -2;41550 -1;45165 -2;45245 -2;41587 -1;45255 -2;45294 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12579 B14784.140;25843 B14784.116;28554 B14784.75;28576 B14784.117;33363 B14784.76;32162 B14784.103;35260 B14784.77;38333 B14784.104;39226 B14784.78;32194 B14784.118;38323 B14784.79;35290 B14784.119;39251 B14784.80;43851 B14784.105;43945 B14784.81;43958 B14784.106;44214 B14784.82;37208 B14784.120;40957 B14784.145;40988 B14784.121;45124 B14784.92;40957 B14784.111;41550 B14784.93;45165 B14784.112;45245 B14784.94;40988 B14784.142;45165 B14784.151;41587 B14784.123;45255 B14784.96;45124 B14784.143;45245 B14784.97;45255 B14784.114;45294 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12578 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-327197) 33554432, degreeTerms% "12578 1;12579 -1;25843 -1;32162 -1;32194 -1;43851 -1;28554 -1;35260 -1;38323 -1;43945 -1;28576 -1;38333 -1;35290 -1;43958 -1;33363 -1;39226 -1;39251 -1;44214 -1;37208 -1;40957 -2;40988 -2;45124 -2;41550 -1;45165 -2;45245 -2;41587 -1;45255 -2;45294 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12579 B14784.140;25843 B14784.116;28554 B14784.75;28576 B14784.117;33363 B14784.76;32162 B14784.103;35260 B14784.77;38333 B14784.104;39226 B14784.78;32194 B14784.118;38323 B14784.79;35290 B14784.119;39251 B14784.80;43851 B14784.105;43945 B14784.81;43958 B14784.106;44214 B14784.82;37208 B14784.120;40957 B14784.145;40988 B14784.121;45124 B14784.92;40957 B14784.111;41550 B14784.93;45165 B14784.112;45245 B14784.94;40988 B14784.142;45165 B14784.151;41587 B14784.123;45255 B14784.96;45124 B14784.143;45245 B14784.97;45255 B14784.114;45294 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1621851) 67108864, degreeTerms% "12582 1;12584 -1;22204 -1;23684 -1;25385 -1;32679 -1;28298 -1;32695 -2;38746 -1;28555 -1;33364 -1;35263 -1;39230 -1;38320 -2;39247 -2;43947 -2;44215 -2;32164 -1;43852 -1;35278 -1;43956 -1;40959 -1;45125 -1;41555 -1;45246 -1;45170 -1;45254 -2;45295 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12584 B14784.139;22204 B14784.67;23684 B14784.68;25385 B14784.69;32679 B14784.70;28298 B14784.71;32695 B14784.72;32695 B14784.73;38746 B14784.74;28555 B14784.75;33364 B14784.76;35263 B14784.77;39230 B14784.78;38320 B14784.79;39247 B14784.80;43947 B14784.81;44215 B14784.82;32164 B14784.83;43852 B14784.128;35278 B14784.85;43956 B14784.86;38320 B14784.87;43947 B14784.88;39247 B14784.89;44215 B14784.129;40959 B14784.91;45125 B14784.92;41555 B14784.93;45246 B14784.94;45170 B14784.95;45254 B14784.96;45254 B14784.97;45295 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-168795) 67108864, degreeTerms% "12582 1;12585 -1;22218 -1;23684 -1;28311 -1;32679 -2;25385 -1;32695 -1;38746 -1;28571 -1;33364 -1;38336 -2;39230 -2;35278 -1;39247 -1;43956 -2;44215 -2;32192 -1;43852 -1;35263 -1;43947 -1;40979 -1;45125 -1;45166 -1;45246 -2;41555 -1;45254 -1;45295 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12585 B14784.139;22218 B14784.130;23684 B14784.68;28311 B14784.100;32679 B14784.70;25385 B14784.146;32695 B14784.72;32679 B14784.102;38746 B14784.74;28571 B14784.117;33364 B14784.76;38336 B14784.104;39230 B14784.78;35278 B14784.119;39247 B14784.80;43956 B14784.106;44215 B14784.82;32192 B14784.125;43852 B14784.128;38336 B14784.108;43956 B14784.86;35263 B14784.127;43947 B14784.88;39230 B14784.110;44215 B14784.129;40979 B14784.121;45125 B14784.92;45166 B14784.112;45246 B14784.94;41555 B14784.148;45254 B14784.96;45246 B14784.114;45295 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-168795) 67108864, degreeTerms% "12582 1;12585 -1;22218 -1;25385 -1;28311 -1;32679 -2;23684 -1;32695 -1;38746 -1;32192 -1;35263 -1;38336 -2;39230 -2;43852 -1;43947 -1;43956 -2;44215 -2;28571 -1;35278 -1;33364 -1;39247 -1;40979 -1;41555 -1;45166 -1;45246 -2;45125 -1;45254 -1;45295 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12585 B14784.139;22218 B14784.130;23684 B14784.68;28311 B14784.100;32679 B14784.70;25385 B14784.146;32695 B14784.72;32679 B14784.102;38746 B14784.74;28571 B14784.117;33364 B14784.76;38336 B14784.104;39230 B14784.78;35278 B14784.119;39247 B14784.80;43956 B14784.106;44215 B14784.82;32192 B14784.125;43852 B14784.128;38336 B14784.108;43956 B14784.86;35263 B14784.127;43947 B14784.88;39230 B14784.110;44215 B14784.129;40979 B14784.121;45125 B14784.92;45166 B14784.112;45246 B14784.94;41555 B14784.148;45254 B14784.96;45246 B14784.114;45295 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1621851) 67108864, degreeTerms% "12582 1;12584 -1;22204 -1;28298 -1;25385 -1;32695 -2;23684 -1;32679 -1;38746 -1;32164 -1;38320 -2;35278 -1;39247 -2;43852 -1;43947 -2;43956 -1;44215 -2;28555 -1;35263 -1;33364 -1;39230 -1;40959 -1;45170 -1;41555 -1;45254 -2;45125 -1;45246 -1;45295 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12584 B14784.139;22204 B14784.67;23684 B14784.68;25385 B14784.69;32679 B14784.70;28298 B14784.71;32695 B14784.72;32695 B14784.73;38746 B14784.74;28555 B14784.75;33364 B14784.76;35263 B14784.77;39230 B14784.78;38320 B14784.79;39247 B14784.80;43947 B14784.81;44215 B14784.82;32164 B14784.83;43852 B14784.128;35278 B14784.85;43956 B14784.86;38320 B14784.87;43947 B14784.88;39247 B14784.89;44215 B14784.129;40959 B14784.91;45125 B14784.92;41555 B14784.93;45246 B14784.94;45170 B14784.95;45254 B14784.96;45254 B14784.97;45295 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (63889) 16777216, degreeTerms% "12582 1;12583 -1;25845 -1;28555 -1;28571 -1;33364 -1;32192 -1;35263 -1;38336 -1;39230 -1;32164 -1;38320 -1;35278 -1;39247 -1;43852 -1;43947 -1;43956 -1;44215 -1;37209 -1;40959 -2;40979 -2;45125 -2;41555 -2;45166 -1;45246 -2;45170 -1;45254 -2;45295 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12583 B14784.139;25845 B14784.153;28555 B14784.75;28571 B14784.117;33364 B14784.76;32192 B14784.103;35263 B14784.77;38336 B14784.104;39230 B14784.78;32164 B14784.118;38320 B14784.79;35278 B14784.119;39247 B14784.80;43852 B14784.105;43947 B14784.81;43956 B14784.106;44215 B14784.82;37209 B14784.154;40959 B14784.91;40979 B14784.121;45125 B14784.92;40979 B14784.141;41555 B14784.93;45166 B14784.112;45246 B14784.94;40959 B14784.142;45170 B14784.95;41555 B14784.148;45254 B14784.96;45125 B14784.149;45254 B14784.97;45246 B14784.114;45295 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12582 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (63889) 16777216, degreeTerms% "12582 1;12583 -1;25845 -1;32164 -1;32192 -1;43852 -1;28571 -1;35278 -1;38336 -1;43956 -1;28555 -1;38320 -1;35263 -1;43947 -1;33364 -1;39247 -1;39230 -1;44215 -1;37209 -1;40959 -2;40979 -2;45125 -2;41555 -2;45166 -1;45246 -2;45170 -1;45254 -2;45295 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12583 B14784.139;25845 B14784.153;28555 B14784.75;28571 B14784.117;33364 B14784.76;32192 B14784.103;35263 B14784.77;38336 B14784.104;39230 B14784.78;32164 B14784.118;38320 B14784.79;35278 B14784.119;39247 B14784.80;43852 B14784.105;43947 B14784.81;43956 B14784.106;44215 B14784.82;37209 B14784.154;40959 B14784.91;40979 B14784.121;45125 B14784.92;40979 B14784.141;41555 B14784.93;45166 B14784.112;45246 B14784.94;40959 B14784.142;45170 B14784.95;41555 B14784.148;45254 B14784.96;45125 B14784.149;45254 B14784.97;45246 B14784.114;45295 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-782215) 67108864, degreeTerms% "12586 1;12592 -1;22271 -1;23728 -1;25398 -1;32774 -1;28378 -1;33227 -1;32842 -1;38747 -1;28775 -1;33584 -1;35301 -1;39345 -1;38532 -1;40411 -1;43972 -1;44229 -1;32295 -1;43908 -1;35334 -1;44020 -1;38869 -1;44216 -1;39430 -1;44285 -1;41025 -1;45184 -1;41617 -1;45356 -1;45343 -1;45516 -1;45403 -1;45600 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12592 B14784.155;22271 B14784.156;23728 B14784.157;25398 B14784.158;32774 B14784.159;28378 B14784.160;33227 B14784.161;32842 B14784.162;38747 B14784.163;28775 B14784.164;33584 B14784.165;35301 B14784.166;39345 B14784.167;38532 B14784.168;40411 B14784.169;43972 B14784.170;44229 B14784.171;32295 B14784.172;43908 B14784.173;35334 B14784.174;44020 B14784.175;38869 B14784.176;44216 B14784.177;39430 B14784.178;44285 B14784.179;41025 B14784.180;45184 B14784.181;41617 B14784.182;45356 B14784.183;45343 B14784.184;45516 B14784.185;45403 B14784.186;45600 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-851979) 67108864, degreeTerms% "12586 1;12591 -1;22754 -1;23728 -1;28412 -1;32774 -1;29003 -1;33227 -1;33295 -1;38747 -1;31407 -1;33584 -1;38832 -1;39345 -1;39189 -1;40411 -1;44178 -1;44229 -1;38162 -1;43908 -1;38600 -1;44020 -1;39257 -1;44216 -1;40460 -1;44285 -1;45128 -1;45184 -1;45296 -1;45356 -1;45431 -1;45516 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12591 B14784.155;22754 B14784.188;23728 B14784.157;28412 B14784.189;32774 B14784.159;29003 B14784.190;33227 B14784.161;33295 B14784.191;38747 B14784.163;31407 B14784.192;33584 B14784.165;38832 B14784.193;39345 B14784.167;39189 B14784.194;40411 B14784.169;44178 B14784.195;44229 B14784.171;38162 B14784.196;43908 B14784.173;38600 B14784.197;44020 B14784.175;39257 B14784.198;44216 B14784.177;40460 B14784.199;44285 B14784.179;45128 B14784.200;45184 B14784.181;45296 B14784.201;45356 B14784.183;45431 B14784.202;45516 B14784.185;45555 B14784.203;45600 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-229953) 16777216, degreeTerms% "12586 1;12590 -1;22320 -1;25398 -1;28412 -1;32774 -1;23770 -1;32842 -1;33295 -1;38747 -1;32321 -1;35301 -1;38832 -1;39345 -1;43863 -1;43972 -1;44178 -1;44229 -1;28840 -1;35334 -1;38600 -1;44020 -1;33661 -1;39430 -1;40460 -1;44285 -1;41055 -1;41617 -1;45296 -1;45356 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12590 B14784.155;22320 B14784.204;25398 B14784.158;28412 B14784.189;32774 B14784.159;23770 B14784.205;32842 B14784.162;33295 B14784.191;38747 B14784.163;32321 B14784.206;35301 B14784.166;38832 B14784.193;39345 B14784.167;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B14784.171;28840 B14784.208;35334 B14784.174;38600 B14784.197;44020 B14784.175;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B14784.179;41055 B14784.210;41617 B14784.182;45296 B14784.201;45356 B14784.183;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-383107) 33554432, degreeTerms% "12586 1;12589 -1;22803 -1;28378 -1;29003 -1;33227 -1;23770 -1;32842 -1;33295 -1;38747 -1;38146 -1;38532 -1;39189 -1;40411 -1;43863 -1;43972 -1;44178 -1;44229 -1;31472 -1;38869 -1;39257 -1;44216 -1;33661 -1;39430 -1;40460 -1;44285 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12589 B14784.155;22803 B14784.212;28378 B14784.160;29003 B14784.190;33227 B14784.161;23770 B14784.205;32842 B14784.162;33295 B14784.191;38747 B14784.163;38146 B14784.213;38532 B14784.168;39189 B14784.194;40411 B14784.169;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B14784.171;31472 B14784.214;38869 B14784.176;39257 B14784.198;44216 B14784.177;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B14784.179;45169 B14784.215;45343 B14784.184;45431 B14784.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-12721) 1048576, degreeTerms% "12586 1;12588 -1;26745 -1;28775 -1;31407 -1;33584 -1;32321 -1;35301 -1;38832 -1;39345 -1;38146 -1;38532 -1;39189 -1;40411 -1;43863 -1;43972 -1;44178 -1;44229 -1;38905 -1;41025 -1;45128 -1;45184 -1;41055 -1;41617 -1;45296 -1;45356 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12588 B14784.155;26745 B14784.216;28775 B14784.164;31407 B14784.192;33584 B14784.165;32321 B14784.206;35301 B14784.166;38832 B14784.193;39345 B14784.167;38146 B14784.213;38532 B14784.168;39189 B14784.194;40411 B14784.169;43863 B14784.207;43972 B14784.170;44178 B14784.195;44229 B14784.171;38905 B14784.217;41025 B14784.180;45128 B14784.200;45184 B14784.181;41055 B14784.210;41617 B14784.182;45296 B14784.201;45356 B14784.183;45169 B14784.215;45343 B14784.184;45431 B14784.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12586 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-84125) 8388608, degreeTerms% "12586 1;12587 -1;26772 -1;32295 -1;38162 -1;43908 -1;28840 -1;35334 -1;38600 -1;44020 -1;31472 -1;38869 -1;39257 -1;44216 -1;33661 -1;39430 -1;40460 -1;44285 -1;38905 -1;41025 -1;45128 -1;45184 -1;41055 -1;41617 -1;45296 -1;45356 -1;45169 -1;45343 -1;45431 -1;45516 -1;45259 -1;45403 -1;45555 -1;45600 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12587 B14784.155;26772 B14784.218;32295 B14784.172;38162 B14784.196;43908 B14784.173;28840 B14784.208;35334 B14784.174;38600 B14784.197;44020 B14784.175;31472 B14784.214;38869 B14784.176;39257 B14784.198;44216 B14784.177;33661 B14784.209;39430 B14784.178;40460 B14784.199;44285 B14784.179;38905 B14784.217;41025 B14784.180;45128 B14784.200;45184 B14784.181;41055 B14784.210;41617 B14784.182;45296 B14784.201;45356 B14784.183;45169 B14784.215;45343 B14784.184;45431 B14784.202;45516 B14784.185;45259 B14784.211;45403 B14784.186;45555 B14784.203;45600 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-116275) 8388608, degreeTerms% "12593 1;12599 -1;22272 -1;23729 -1;25393 -1;32775 -1;28379 -1;33229 -1;32793 -1;38748 -1;28776 -1;33585 -1;35293 -1;39346 -1;38534 -1;40413 -1;43973 -1;44230 -1;32278 -1;43878 -1;35298 -1;43987 -1;38847 -1;44193 -1;39367 -1;44247 -1;40995 -1;45185 -1;41591 -1;45357 -1;45318 -1;45517 -1;45378 -1;45601 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12599 B14784.155;22272 B14784.156;23729 B14784.157;25393 B14784.158;32775 B14784.159;28379 B14784.160;33229 B14784.161;32793 B14784.162;38748 B14784.163;28776 B14784.164;33585 B14784.165;35293 B14784.166;39346 B14784.167;38534 B14784.168;40413 B14784.169;43973 B14784.170;44230 B14784.171;32278 B14784.172;43878 B14784.173;35298 B14784.174;43987 B14784.175;38847 B14784.219;44193 B14784.220;39367 B14784.178;44247 B14784.179;40995 B14784.180;45185 B14784.181;41591 B14784.182;45357 B14784.183;45318 B14784.221;45517 B14784.185;45378 B14784.222;45601 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-742591) 67108864, degreeTerms% "12593 1;12598 -1;22758 -1;23729 -1;28391 -1;32775 -1;29011 -1;33229 -1;33256 -1;38748 -1;31411 -1;33585 -1;38833 -1;39346 -1;39194 -1;40413 -1;44179 -1;44230 -1;38166 -1;43878 -1;38561 -1;43987 -1;39242 -1;44193 -1;40435 -1;44247 -1;45129 -1;45185 -1;45297 -1;45357 -1;45432 -1;45517 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12598 B14784.155;22758 B14784.188;23729 B14784.157;28391 B14784.189;32775 B14784.159;29011 B14784.190;33229 B14784.161;33256 B14784.191;38748 B14784.163;31411 B14784.192;33585 B14784.165;38833 B14784.193;39346 B14784.167;39194 B14784.194;40413 B14784.169;44179 B14784.195;44230 B14784.171;38166 B14784.223;43878 B14784.173;38561 B14784.197;43987 B14784.175;39242 B14784.198;44193 B14784.220;40435 B14784.199;44247 B14784.179;45129 B14784.224;45185 B14784.181;45297 B14784.201;45357 B14784.183;45432 B14784.202;45517 B14784.185;45530 B14784.203;45601 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-300569) 33554432, degreeTerms% "12593 1;12597 -1;22287 -1;25393 -1;28391 -1;32775 -1;23742 -1;32793 -1;33256 -1;38748 -1;32282 -1;35293 -1;38833 -1;39346 -1;43864 -1;43973 -1;44179 -1;44230 -1;28795 -1;35298 -1;38561 -1;43987 -1;33606 -1;39367 -1;40435 -1;44247 -1;40999 -1;41591 -1;45297 -1;45357 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12597 B14784.155;22287 B14784.204;25393 B14784.158;28391 B14784.189;32775 B14784.159;23742 B14784.205;32793 B14784.162;33256 B14784.191;38748 B14784.163;32282 B14784.206;35293 B14784.166;38833 B14784.193;39346 B14784.167;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B14784.171;28795 B14784.208;35298 B14784.174;38561 B14784.197;43987 B14784.175;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B14784.179;40999 B14784.210;41591 B14784.182;45297 B14784.201;45357 B14784.183;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1157371) 67108864, degreeTerms% "12593 1;12596 -1;22791 -1;28379 -1;29011 -1;33229 -1;23742 -1;32793 -1;33256 -1;38748 -1;38148 -1;38534 -1;39194 -1;40413 -1;43864 -1;43973 -1;44179 -1;44230 -1;31451 -1;38847 -1;39242 -1;44193 -1;33606 -1;39367 -1;40435 -1;44247 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12596 B14784.155;22791 B14784.212;28379 B14784.160;29011 B14784.190;33229 B14784.161;23742 B14784.205;32793 B14784.162;33256 B14784.191;38748 B14784.163;38148 B14784.213;38534 B14784.168;39194 B14784.194;40413 B14784.169;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B14784.171;31451 B14784.214;38847 B14784.219;39242 B14784.198;44193 B14784.220;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B14784.179;45136 B14784.215;45318 B14784.221;45432 B14784.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1615867) 67108864, degreeTerms% "12593 1;12595 -1;26746 -1;28776 -1;31411 -1;33585 -1;32282 -1;35293 -1;38833 -1;39346 -1;38148 -1;38534 -1;39194 -1;40413 -1;43864 -1;43973 -1;44179 -1;44230 -1;38903 -1;40995 -1;45129 -1;45185 -1;40999 -1;41591 -1;45297 -1;45357 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12595 B14784.155;26746 B14784.216;28776 B14784.164;31411 B14784.192;33585 B14784.165;32282 B14784.206;35293 B14784.166;38833 B14784.193;39346 B14784.167;38148 B14784.213;38534 B14784.168;39194 B14784.194;40413 B14784.169;43864 B14784.207;43973 B14784.170;44179 B14784.195;44230 B14784.171;38903 B14784.217;40995 B14784.180;45129 B14784.224;45185 B14784.181;40999 B14784.210;41591 B14784.182;45297 B14784.201;45357 B14784.183;45136 B14784.215;45318 B14784.221;45432 B14784.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12593 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-722039) 67108864, degreeTerms% "12593 1;12594 -1;26757 -1;32278 -1;38166 -1;43878 -1;28795 -1;35298 -1;38561 -1;43987 -1;31451 -1;38847 -1;39242 -1;44193 -1;33606 -1;39367 -1;40435 -1;44247 -1;38903 -1;40995 -1;45129 -1;45185 -1;40999 -1;41591 -1;45297 -1;45357 -1;45136 -1;45318 -1;45432 -1;45517 -1;45205 -1;45378 -1;45530 -1;45601 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12594 B14784.155;26757 B14784.218;32278 B14784.172;38166 B14784.223;43878 B14784.173;28795 B14784.208;35298 B14784.174;38561 B14784.197;43987 B14784.175;31451 B14784.214;38847 B14784.219;39242 B14784.198;44193 B14784.220;33606 B14784.209;39367 B14784.178;40435 B14784.199;44247 B14784.179;38903 B14784.217;40995 B14784.180;45129 B14784.224;45185 B14784.181;40999 B14784.210;41591 B14784.182;45297 B14784.201;45357 B14784.183;45136 B14784.215;45318 B14784.221;45432 B14784.202;45517 B14784.185;45205 B14784.211;45378 B14784.222;45530 B14784.203;45601 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-404741) 67108864, degreeTerms% "12600 1;12606 -1;22273 -1;23730 -1;25399 -1;32776 -1;28368 -1;33228 -1;32827 -1;38749 -1;28777 -1;33586 -1;35303 -1;39348 -1;38533 -1;40412 -1;43974 -1;44231 -1;32287 -1;43899 -1;35331 -1;44011 -1;38846 -1;44192 -1;39405 -1;44271 -1;41026 -1;45186 -1;41618 -1;45358 -1;45338 -1;45518 -1;45398 -1;45602 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12606 B14784.155;22273 B14784.156;23730 B14784.157;25399 B14784.158;32776 B14784.159;28368 B14784.160;33228 B14784.161;32827 B14784.162;38749 B14784.163;28777 B14784.164;33586 B14784.165;35303 B14784.166;39348 B14784.167;38533 B14784.168;40412 B14784.169;43974 B14784.170;44231 B14784.171;32287 B14784.172;43899 B14784.173;35331 B14784.174;44011 B14784.175;38846 B14784.176;44192 B14784.177;39405 B14784.178;44271 B14784.179;41026 B14784.180;45186 B14784.181;41618 B14784.182;45358 B14784.183;45338 B14784.184;45518 B14784.185;45398 B14784.186;45602 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-18785) 67108864, degreeTerms% "12600 1;12605 -1;22759 -1;23730 -1;28415 -1;32776 -1;29007 -1;33228 -1;33280 -1;38749 -1;31412 -1;33586 -1;38834 -1;39348 -1;39193 -1;40412 -1;44180 -1;44231 -1;38168 -1;43899 -1;38585 -1;44011 -1;39208 -1;44192 -1;40449 -1;44271 -1;45130 -1;45186 -1;45298 -1;45358 -1;45433 -1;45518 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12605 B14784.155;22759 B14784.188;23730 B14784.157;28415 B14784.189;32776 B14784.159;29007 B14784.190;33228 B14784.161;33280 B14784.191;38749 B14784.163;31412 B14784.192;33586 B14784.165;38834 B14784.193;39348 B14784.167;39193 B14784.194;40412 B14784.169;44180 B14784.195;44231 B14784.171;38168 B14784.196;43899 B14784.173;38585 B14784.197;44011 B14784.175;39208 B14784.198;44192 B14784.177;40449 B14784.199;44271 B14784.179;45130 B14784.200;45186 B14784.181;45298 B14784.201;45358 B14784.183;45433 B14784.202;45518 B14784.185;45548 B14784.203;45602 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-460879) 33554432, degreeTerms% "12600 1;12604 -1;22313 -1;25399 -1;28415 -1;32776 -1;23762 -1;32827 -1;33280 -1;38749 -1;32323 -1;35303 -1;38834 -1;39348 -1;43865 -1;43974 -1;44180 -1;44231 -1;28837 -1;35331 -1;38585 -1;44011 -1;33640 -1;39405 -1;40449 -1;44271 -1;41050 -1;41618 -1;45298 -1;45358 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12604 B14784.155;22313 B14784.204;25399 B14784.158;28415 B14784.189;32776 B14784.159;23762 B14784.205;32827 B14784.162;33280 B14784.191;38749 B14784.163;32323 B14784.206;35303 B14784.166;38834 B14784.193;39348 B14784.167;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B14784.171;28837 B14784.208;35331 B14784.174;38585 B14784.197;44011 B14784.175;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B14784.179;41050 B14784.210;41618 B14784.182;45298 B14784.201;45358 B14784.183;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-135573) 16777216, degreeTerms% "12600 1;12603 -1;22770 -1;28368 -1;29007 -1;33228 -1;23762 -1;32827 -1;33280 -1;38749 -1;38147 -1;38533 -1;39193 -1;40412 -1;43865 -1;43974 -1;44180 -1;44231 -1;31427 -1;38846 -1;39208 -1;44192 -1;33640 -1;39405 -1;40449 -1;44271 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12603 B14784.155;22770 B14784.212;28368 B14784.160;29007 B14784.190;33228 B14784.161;23762 B14784.205;32827 B14784.162;33280 B14784.191;38749 B14784.163;38147 B14784.213;38533 B14784.168;39193 B14784.194;40412 B14784.169;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B14784.171;31427 B14784.214;38846 B14784.176;39208 B14784.198;44192 B14784.177;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B14784.179;45168 B14784.215;45338 B14784.184;45433 B14784.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-892703) 67108864, degreeTerms% "12600 1;12602 -1;26747 -1;28777 -1;31412 -1;33586 -1;32323 -1;35303 -1;38834 -1;39348 -1;38147 -1;38533 -1;39193 -1;40412 -1;43865 -1;43974 -1;44180 -1;44231 -1;38906 -1;41026 -1;45130 -1;45186 -1;41050 -1;41618 -1;45298 -1;45358 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12602 B14784.155;26747 B14784.216;28777 B14784.164;31412 B14784.192;33586 B14784.165;32323 B14784.206;35303 B14784.166;38834 B14784.193;39348 B14784.167;38147 B14784.213;38533 B14784.168;39193 B14784.194;40412 B14784.169;43865 B14784.207;43974 B14784.170;44180 B14784.195;44231 B14784.171;38906 B14784.217;41026 B14784.180;45130 B14784.200;45186 B14784.181;41050 B14784.210;41618 B14784.182;45298 B14784.201;45358 B14784.183;45168 B14784.215;45338 B14784.184;45433 B14784.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12600 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1525365) 67108864, degreeTerms% "12600 1;12601 -1;26769 -1;32287 -1;38168 -1;43899 -1;28837 -1;35331 -1;38585 -1;44011 -1;31427 -1;38846 -1;39208 -1;44192 -1;33640 -1;39405 -1;40449 -1;44271 -1;38906 -1;41026 -1;45130 -1;45186 -1;41050 -1;41618 -1;45298 -1;45358 -1;45168 -1;45338 -1;45433 -1;45518 -1;45250 -1;45398 -1;45548 -1;45602 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12601 B14784.155;26769 B14784.218;32287 B14784.172;38168 B14784.196;43899 B14784.173;28837 B14784.208;35331 B14784.174;38585 B14784.197;44011 B14784.175;31427 B14784.214;38846 B14784.176;39208 B14784.198;44192 B14784.177;33640 B14784.209;39405 B14784.178;40449 B14784.199;44271 B14784.179;38906 B14784.217;41026 B14784.180;45130 B14784.200;45186 B14784.181;41050 B14784.210;41618 B14784.182;45298 B14784.201;45358 B14784.183;45168 B14784.215;45338 B14784.184;45433 B14784.202;45518 B14784.185;45250 B14784.211;45398 B14784.186;45548 B14784.203;45602 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-916053) 33554432, degreeTerms% "12607 1;12613 -1;22274 -1;23731 -1;25400 -1;32778 -1;28380 -1;33231 -1;32843 -1;38751 -1;28778 -1;33588 -1;35302 -1;39349 -1;38536 -1;40414 -1;43975 -1;44232 -1;32268 -1;43909 -1;35327 -1;44022 -1;38867 -1;44218 -1;39423 -1;44286 -1;41006 -1;45187 -1;41597 -1;45359 -1;45344 -1;45519 -1;45404 -1;45603 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12613 B14784.155;22274 B14784.156;23731 B14784.157;25400 B14784.158;32778 B14784.159;28380 B14784.160;33231 B14784.161;32843 B14784.162;38751 B14784.163;28778 B14784.164;33588 B14784.165;35302 B14784.166;39349 B14784.167;38536 B14784.168;40414 B14784.169;43975 B14784.170;44232 B14784.171;32268 B14784.172;43909 B14784.173;35327 B14784.174;44022 B14784.175;38867 B14784.176;44218 B14784.177;39423 B14784.178;44286 B14784.179;41006 B14784.180;45187 B14784.181;41597 B14784.182;45359 B14784.183;45344 B14784.221;45519 B14784.185;45404 B14784.222;45603 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-728725) 33554432, degreeTerms% "12607 1;12612 -1;22760 -1;23731 -1;28417 -1;32778 -1;29012 -1;33231 -1;33298 -1;38751 -1;31413 -1;33588 -1;38835 -1;39349 -1;39195 -1;40414 -1;44181 -1;44232 -1;38164 -1;43909 -1;38602 -1;44022 -1;39259 -1;44218 -1;40462 -1;44286 -1;45131 -1;45187 -1;45299 -1;45359 -1;45434 -1;45519 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12612 B14784.155;22760 B14784.188;23731 B14784.157;28417 B14784.189;32778 B14784.159;29012 B14784.190;33231 B14784.161;33298 B14784.191;38751 B14784.163;31413 B14784.192;33588 B14784.165;38835 B14784.193;39349 B14784.167;39195 B14784.194;40414 B14784.169;44181 B14784.195;44232 B14784.171;38164 B14784.196;43909 B14784.173;38602 B14784.197;44022 B14784.175;39259 B14784.198;44218 B14784.177;40462 B14784.199;44286 B14784.179;45131 B14784.200;45187 B14784.181;45299 B14784.201;45359 B14784.183;45434 B14784.202;45519 B14784.185;45556 B14784.203;45603 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-337371) 16777216, degreeTerms% "12607 1;12611 -1;22321 -1;25400 -1;28417 -1;32778 -1;23771 -1;32843 -1;33298 -1;38751 -1;32322 -1;35302 -1;38835 -1;39349 -1;43866 -1;43975 -1;44181 -1;44232 -1;28825 -1;35327 -1;38602 -1;44022 -1;33655 -1;39423 -1;40462 -1;44286 -1;41044 -1;41597 -1;45299 -1;45359 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12611 B14784.155;22321 B14784.204;25400 B14784.158;28417 B14784.189;32778 B14784.159;23771 B14784.205;32843 B14784.162;33298 B14784.191;38751 B14784.163;32322 B14784.206;35302 B14784.166;38835 B14784.193;39349 B14784.167;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B14784.171;28825 B14784.208;35327 B14784.174;38602 B14784.197;44022 B14784.175;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B14784.179;41044 B14784.210;41597 B14784.182;45299 B14784.201;45359 B14784.183;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-357097) 16777216, degreeTerms% "12607 1;12610 -1;22804 -1;28380 -1;29012 -1;33231 -1;23771 -1;32843 -1;33298 -1;38751 -1;38149 -1;38536 -1;39195 -1;40414 -1;43866 -1;43975 -1;44181 -1;44232 -1;31466 -1;38867 -1;39259 -1;44218 -1;33655 -1;39423 -1;40462 -1;44286 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12610 B14784.155;22804 B14784.212;28380 B14784.160;29012 B14784.190;33231 B14784.161;23771 B14784.205;32843 B14784.162;33298 B14784.191;38751 B14784.163;38149 B14784.213;38536 B14784.168;39195 B14784.194;40414 B14784.169;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B14784.171;31466 B14784.214;38867 B14784.176;39259 B14784.198;44218 B14784.177;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B14784.179;45154 B14784.215;45344 B14784.221;45434 B14784.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2543683) 33554432, degreeTerms% "12607 1;12609 -1;26748 -1;28778 -1;31413 -1;33588 -1;32322 -1;35302 -1;38835 -1;39349 -1;38149 -1;38536 -1;39195 -1;40414 -1;43866 -1;43975 -1;44181 -1;44232 -1;38885 -1;41006 -1;45131 -1;45187 -1;41044 -1;41597 -1;45299 -1;45359 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12609 B14784.155;26748 B14784.216;28778 B14784.164;31413 B14784.192;33588 B14784.165;32322 B14784.206;35302 B14784.166;38835 B14784.193;39349 B14784.167;38149 B14784.213;38536 B14784.168;39195 B14784.194;40414 B14784.169;43866 B14784.207;43975 B14784.170;44181 B14784.195;44232 B14784.171;38885 B14784.225;41006 B14784.180;45131 B14784.200;45187 B14784.181;41044 B14784.210;41597 B14784.182;45299 B14784.201;45359 B14784.183;45154 B14784.215;45344 B14784.221;45434 B14784.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12607 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-791161) 33554432, degreeTerms% "12607 1;12608 -1;26727 -1;32268 -1;38164 -1;43909 -1;28825 -1;35327 -1;38602 -1;44022 -1;31466 -1;38867 -1;39259 -1;44218 -1;33655 -1;39423 -1;40462 -1;44286 -1;38885 -1;41006 -1;45131 -1;45187 -1;41044 -1;41597 -1;45299 -1;45359 -1;45154 -1;45344 -1;45434 -1;45519 -1;45257 -1;45404 -1;45556 -1;45603 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12608 B14784.155;26727 B14784.218;32268 B14784.172;38164 B14784.196;43909 B14784.173;28825 B14784.208;35327 B14784.174;38602 B14784.197;44022 B14784.175;31466 B14784.214;38867 B14784.176;39259 B14784.198;44218 B14784.177;33655 B14784.209;39423 B14784.178;40462 B14784.199;44286 B14784.179;38885 B14784.225;41006 B14784.180;45131 B14784.200;45187 B14784.181;41044 B14784.210;41597 B14784.182;45299 B14784.201;45359 B14784.183;45154 B14784.215;45344 B14784.221;45434 B14784.202;45519 B14784.185;45257 B14784.211;45404 B14784.222;45556 B14784.203;45603 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-247263) 67108864, degreeTerms% "12614 1;12620 -1;22276 -1;23732 -1;25402 -1;32779 -1;28385 -1;33232 -1;32803 -1;38752 -1;28783 -1;33589 -1;35305 -1;39350 -1;38537 -1;40415 -1;43976 -1;44233 -1;32301 -1;43886 -1;35320 -1;43996 -1;38856 -1;44203 -1;39388 -1;44257 -1;41028 -1;45191 -1;41619 -1;45364 -1;45327 -1;45520 -1;45387 -1;45604 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12620 B14784.155;22276 B14784.156;23732 B14784.157;25402 B14784.158;32779 B14784.159;28385 B14784.160;33232 B14784.161;32803 B14784.162;38752 B14784.163;28783 B14784.164;33589 B14784.165;35305 B14784.166;39350 B14784.167;38537 B14784.168;40415 B14784.169;43976 B14784.170;44233 B14784.171;32301 B14784.172;43886 B14784.173;35320 B14784.174;43996 B14784.175;38856 B14784.219;44203 B14784.220;39388 B14784.178;44257 B14784.179;41028 B14784.180;45191 B14784.181;41619 B14784.182;45364 B14784.183;45327 B14784.221;45520 B14784.185;45387 B14784.222;45604 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-205205) 67108864, degreeTerms% "12614 1;12619 -1;22755 -1;23732 -1;28372 -1;32779 -1;29004 -1;33232 -1;33246 -1;38752 -1;31408 -1;33589 -1;38833 -1;39350 -1;39190 -1;40415 -1;44179 -1;44233 -1;38158 -1;43886 -1;38551 -1;43996 -1;39235 -1;44203 -1;40426 -1;44257 -1;45135 -1;45191 -1;45304 -1;45364 -1;45435 -1;45520 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12619 B14784.155;22755 B14784.188;23732 B14784.157;28372 B14784.189;32779 B14784.159;29004 B14784.190;33232 B14784.161;33246 B14784.191;38752 B14784.163;31408 B14784.192;33589 B14784.165;38833 B14784.226;39350 B14784.167;39190 B14784.194;40415 B14784.169;44179 B14784.227;44233 B14784.171;38158 B14784.196;43886 B14784.173;38551 B14784.197;43996 B14784.175;39235 B14784.198;44203 B14784.220;40426 B14784.199;44257 B14784.179;45135 B14784.200;45191 B14784.181;45304 B14784.201;45364 B14784.183;45435 B14784.202;45520 B14784.185;45537 B14784.203;45604 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-334231) 33554432, degreeTerms% "12614 1;12618 -1;22295 -1;25402 -1;28372 -1;32779 -1;23749 -1;32803 -1;33246 -1;38752 -1;32291 -1;35305 -1;38833 -1;39350 -1;43867 -1;43976 -1;44179 -1;44233 -1;28804 -1;35320 -1;38551 -1;43996 -1;33616 -1;39388 -1;40426 -1;44257 -1;41037 -1;41619 -1;45304 -1;45364 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12618 B14784.155;22295 B14784.204;25402 B14784.158;28372 B14784.189;32779 B14784.159;23749 B14784.205;32803 B14784.162;33246 B14784.191;38752 B14784.163;32291 B14784.206;35305 B14784.166;38833 B14784.226;39350 B14784.167;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B14784.171;28804 B14784.208;35320 B14784.174;38551 B14784.197;43996 B14784.175;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B14784.179;41037 B14784.210;41619 B14784.182;45304 B14784.201;45364 B14784.183;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1272851) 67108864, degreeTerms% "12614 1;12617 -1;22796 -1;28385 -1;29004 -1;33232 -1;23749 -1;32803 -1;33246 -1;38752 -1;38150 -1;38537 -1;39190 -1;40415 -1;43867 -1;43976 -1;44179 -1;44233 -1;31457 -1;38856 -1;39235 -1;44203 -1;33616 -1;39388 -1;40426 -1;44257 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12617 B14784.155;22796 B14784.212;28385 B14784.160;29004 B14784.190;33232 B14784.161;23749 B14784.205;32803 B14784.162;33246 B14784.191;38752 B14784.163;38150 B14784.213;38537 B14784.168;39190 B14784.194;40415 B14784.169;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B14784.171;31457 B14784.214;38856 B14784.219;39235 B14784.198;44203 B14784.220;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B14784.179;45148 B14784.228;45327 B14784.221;45435 B14784.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-632441) 67108864, degreeTerms% "12614 1;12616 -1;26749 -1;28783 -1;31408 -1;33589 -1;32291 -1;35305 -1;38833 -1;39350 -1;38150 -1;38537 -1;39190 -1;40415 -1;43867 -1;43976 -1;44179 -1;44233 -1;38907 -1;41028 -1;45135 -1;45191 -1;41037 -1;41619 -1;45304 -1;45364 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12616 B14784.155;26749 B14784.216;28783 B14784.164;31408 B14784.192;33589 B14784.165;32291 B14784.206;35305 B14784.166;38833 B14784.226;39350 B14784.167;38150 B14784.213;38537 B14784.168;39190 B14784.194;40415 B14784.169;43867 B14784.207;43976 B14784.170;44179 B14784.227;44233 B14784.171;38907 B14784.217;41028 B14784.180;45135 B14784.200;45191 B14784.181;41037 B14784.210;41619 B14784.182;45304 B14784.201;45364 B14784.183;45148 B14784.228;45327 B14784.221;45435 B14784.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12614 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-133635) 16777216, degreeTerms% "12614 1;12615 -1;26762 -1;32301 -1;38158 -1;43886 -1;28804 -1;35320 -1;38551 -1;43996 -1;31457 -1;38856 -1;39235 -1;44203 -1;33616 -1;39388 -1;40426 -1;44257 -1;38907 -1;41028 -1;45135 -1;45191 -1;41037 -1;41619 -1;45304 -1;45364 -1;45148 -1;45327 -1;45435 -1;45520 -1;45215 -1;45387 -1;45537 -1;45604 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12615 B14784.155;26762 B14784.218;32301 B14784.172;38158 B14784.196;43886 B14784.173;28804 B14784.208;35320 B14784.174;38551 B14784.197;43996 B14784.175;31457 B14784.214;38856 B14784.219;39235 B14784.198;44203 B14784.220;33616 B14784.209;39388 B14784.178;40426 B14784.199;44257 B14784.179;38907 B14784.217;41028 B14784.180;45135 B14784.200;45191 B14784.181;41037 B14784.210;41619 B14784.182;45304 B14784.201;45364 B14784.183;45148 B14784.228;45327 B14784.221;45435 B14784.202;45520 B14784.185;45215 B14784.211;45387 B14784.222;45537 B14784.203;45604 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-927265) 67108864, degreeTerms% "12621 1;12627 -1;22277 -1;23733 -1;25406 -1;32781 -1;28386 -1;33234 -1;32845 -1;38754 -1;28784 -1;33591 -1;35308 -1;39352 -1;38538 -1;40416 -1;43977 -1;44234 -1;32297 -1;43910 -1;35336 -1;44024 -1;38871 -1;44220 -1;39432 -1;44289 -1;41033 -1;45192 -1;41624 -1;45365 -1;45345 -1;45521 -1;45405 -1;45605 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12627 B14784.155;22277 B14784.156;23733 B14784.157;25406 B14784.158;32781 B14784.159;28386 B14784.160;33234 B14784.161;32845 B14784.162;38754 B14784.163;28784 B14784.164;33591 B14784.165;35308 B14784.166;39352 B14784.167;38538 B14784.168;40416 B14784.169;43977 B14784.170;44234 B14784.171;32297 B14784.172;43910 B14784.173;35336 B14784.174;44024 B14784.175;38871 B14784.176;44220 B14784.177;39432 B14784.178;44289 B14784.179;41033 B14784.180;45192 B14784.181;41624 B14784.182;45365 B14784.183;45345 B14784.184;45521 B14784.185;45405 B14784.186;45605 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-202033) 16777216, degreeTerms% "12621 1;12626 -1;22756 -1;23733 -1;28413 -1;32781 -1;29005 -1;33234 -1;33296 -1;38754 -1;31410 -1;33591 -1;38835 -1;39352 -1;39192 -1;40416 -1;44181 -1;44234 -1;38148 -1;43910 -1;38596 -1;44024 -1;39253 -1;44220 -1;40458 -1;44289 -1;45136 -1;45192 -1;45305 -1;45365 -1;45436 -1;45521 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12626 B14784.155;22756 B14784.188;23733 B14784.157;28413 B14784.189;32781 B14784.159;29005 B14784.190;33234 B14784.161;33296 B14784.191;38754 B14784.163;31410 B14784.192;33591 B14784.165;38835 B14784.226;39352 B14784.167;39192 B14784.194;40416 B14784.169;44181 B14784.227;44234 B14784.171;38148 B14784.196;43910 B14784.173;38596 B14784.197;44024 B14784.175;39253 B14784.198;44220 B14784.177;40458 B14784.199;44289 B14784.179;45136 B14784.200;45192 B14784.181;45305 B14784.201;45365 B14784.183;45436 B14784.202;45521 B14784.185;45557 B14784.203;45605 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1810479) 67108864, degreeTerms% "12621 1;12625 -1;22322 -1;25406 -1;28413 -1;32781 -1;23772 -1;32845 -1;33296 -1;38754 -1;32324 -1;35308 -1;38835 -1;39352 -1;43868 -1;43977 -1;44181 -1;44234 -1;28830 -1;35336 -1;38596 -1;44024 -1;33658 -1;39432 -1;40458 -1;44289 -1;41057 -1;41624 -1;45305 -1;45365 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12625 B14784.155;22322 B14784.204;25406 B14784.158;28413 B14784.189;32781 B14784.159;23772 B14784.205;32845 B14784.162;33296 B14784.191;38754 B14784.163;32324 B14784.206;35308 B14784.166;38835 B14784.226;39352 B14784.167;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B14784.171;28830 B14784.208;35336 B14784.174;38596 B14784.197;44024 B14784.175;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B14784.179;41057 B14784.210;41624 B14784.182;45305 B14784.201;45365 B14784.183;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-142845) 8388608, degreeTerms% "12621 1;12624 -1;22805 -1;28386 -1;29005 -1;33234 -1;23772 -1;32845 -1;33296 -1;38754 -1;38151 -1;38538 -1;39192 -1;40416 -1;43868 -1;43977 -1;44181 -1;44234 -1;31469 -1;38871 -1;39253 -1;44220 -1;33658 -1;39432 -1;40458 -1;44289 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12624 B14784.155;22805 B14784.212;28386 B14784.160;29005 B14784.190;33234 B14784.161;23772 B14784.205;32845 B14784.162;33296 B14784.191;38754 B14784.163;38151 B14784.213;38538 B14784.168;39192 B14784.194;40416 B14784.169;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B14784.171;31469 B14784.214;38871 B14784.176;39253 B14784.198;44220 B14784.177;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B14784.179;45164 B14784.215;45345 B14784.184;45436 B14784.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1494739) 67108864, degreeTerms% "12621 1;12623 -1;26750 -1;28784 -1;31410 -1;33591 -1;32324 -1;35308 -1;38835 -1;39352 -1;38151 -1;38538 -1;39192 -1;40416 -1;43868 -1;43977 -1;44181 -1;44234 -1;38894 -1;41033 -1;45136 -1;45192 -1;41057 -1;41624 -1;45305 -1;45365 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12623 B14784.155;26750 B14784.216;28784 B14784.164;31410 B14784.192;33591 B14784.165;32324 B14784.206;35308 B14784.166;38835 B14784.226;39352 B14784.167;38151 B14784.213;38538 B14784.168;39192 B14784.194;40416 B14784.169;43868 B14784.207;43977 B14784.170;44181 B14784.227;44234 B14784.171;38894 B14784.225;41033 B14784.180;45136 B14784.200;45192 B14784.181;41057 B14784.210;41624 B14784.182;45305 B14784.201;45365 B14784.183;45164 B14784.215;45345 B14784.184;45436 B14784.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12621 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1778463) 67108864, degreeTerms% "12621 1;12622 -1;26736 -1;32297 -1;38148 -1;43910 -1;28830 -1;35336 -1;38596 -1;44024 -1;31469 -1;38871 -1;39253 -1;44220 -1;33658 -1;39432 -1;40458 -1;44289 -1;38894 -1;41033 -1;45136 -1;45192 -1;41057 -1;41624 -1;45305 -1;45365 -1;45164 -1;45345 -1;45436 -1;45521 -1;45260 -1;45405 -1;45557 -1;45605 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12622 B14784.155;26736 B14784.218;32297 B14784.172;38148 B14784.196;43910 B14784.173;28830 B14784.208;35336 B14784.174;38596 B14784.197;44024 B14784.175;31469 B14784.214;38871 B14784.176;39253 B14784.198;44220 B14784.177;33658 B14784.209;39432 B14784.178;40458 B14784.199;44289 B14784.179;38894 B14784.225;41033 B14784.180;45136 B14784.200;45192 B14784.181;41057 B14784.210;41624 B14784.182;45305 B14784.201;45365 B14784.183;45164 B14784.215;45345 B14784.184;45436 B14784.202;45521 B14784.185;45260 B14784.211;45405 B14784.186;45557 B14784.203;45605 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1362831) 67108864, degreeTerms% "12628 1;12631 -1;22278 -1;23734 -1;25403 -1;32782 -2;28382 -1;33235 -1;38755 -1;28785 -1;33595 -1;35306 -2;39355 -2;38540 -1;40418 -1;43978 -2;44236 -2;32299 -1;43869 -1;38837 -1;44182 -1;41029 -1;45194 -1;41620 -1;45367 -2;45307 -1;45522 -1;45606 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12631 B14784.229;22278 B14784.156;23734 B14784.157;25403 B14784.158;32782 B14784.159;28382 B14784.160;33235 B14784.161;32782 B14784.162;38755 B14784.163;28785 B14784.164;33595 B14784.165;35306 B14784.166;39355 B14784.167;38540 B14784.168;40418 B14784.169;43978 B14784.170;44236 B14784.171;32299 B14784.172;43869 B14784.173;35306 B14784.174;43978 B14784.175;38837 B14784.176;44182 B14784.177;39355 B14784.178;44236 B14784.179;41029 B14784.180;45194 B14784.181;41620 B14784.182;45367 B14784.183;45307 B14784.221;45522 B14784.185;45367 B14784.222;45606 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-306679) 33554432, degreeTerms% "12628 1;12630 -1;22761 -1;23734 -1;28382 -1;32782 -1;29008 -1;33235 -2;38755 -1;31417 -1;33595 -1;38837 -1;39355 -1;39197 -2;40418 -2;44182 -2;44236 -2;38153 -1;43869 -1;38540 -1;43978 -1;45138 -1;45194 -1;45307 -1;45367 -1;45437 -1;45522 -2;45606 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12630 B14784.229;22761 B14784.188;23734 B14784.157;28382 B14784.189;32782 B14784.159;29008 B14784.190;33235 B14784.161;33235 B14784.191;38755 B14784.163;31417 B14784.192;33595 B14784.165;38837 B14784.226;39355 B14784.167;39197 B14784.194;40418 B14784.169;44182 B14784.227;44236 B14784.171;38153 B14784.223;43869 B14784.173;38540 B14784.197;43978 B14784.175;39197 B14784.198;44182 B14784.177;40418 B14784.199;44236 B14784.179;45138 B14784.200;45194 B14784.181;45307 B14784.201;45367 B14784.183;45437 B14784.202;45522 B14784.185;45522 B14784.203;45606 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1362831) 67108864, degreeTerms% "12628 1;12631 -1;22278 -1;25403 -1;28382 -1;32782 -2;23734 -1;33235 -1;38755 -1;32299 -1;35306 -2;38837 -1;39355 -2;43869 -1;43978 -2;44182 -1;44236 -2;28785 -1;38540 -1;33595 -1;40418 -1;41029 -1;41620 -1;45307 -1;45367 -2;45194 -1;45522 -1;45606 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12631 B14784.229;22278 B14784.156;23734 B14784.157;25403 B14784.158;32782 B14784.159;28382 B14784.160;33235 B14784.161;32782 B14784.162;38755 B14784.163;28785 B14784.164;33595 B14784.165;35306 B14784.166;39355 B14784.167;38540 B14784.168;40418 B14784.169;43978 B14784.170;44236 B14784.171;32299 B14784.172;43869 B14784.173;35306 B14784.174;43978 B14784.175;38837 B14784.176;44182 B14784.177;39355 B14784.178;44236 B14784.179;41029 B14784.180;45194 B14784.181;41620 B14784.182;45367 B14784.183;45307 B14784.221;45522 B14784.185;45367 B14784.222;45606 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-306679) 33554432, degreeTerms% "12628 1;12630 -1;22761 -1;28382 -1;29008 -1;33235 -2;23734 -1;32782 -1;38755 -1;38153 -1;38540 -1;39197 -2;40418 -2;43869 -1;43978 -1;44182 -2;44236 -2;31417 -1;38837 -1;33595 -1;39355 -1;45138 -1;45307 -1;45437 -1;45522 -2;45194 -1;45367 -1;45606 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12630 B14784.229;22761 B14784.188;23734 B14784.157;28382 B14784.189;32782 B14784.159;29008 B14784.190;33235 B14784.161;33235 B14784.191;38755 B14784.163;31417 B14784.192;33595 B14784.165;38837 B14784.226;39355 B14784.167;39197 B14784.194;40418 B14784.169;44182 B14784.227;44236 B14784.171;38153 B14784.223;43869 B14784.173;38540 B14784.197;43978 B14784.175;39197 B14784.198;44182 B14784.177;40418 B14784.199;44236 B14784.179;45138 B14784.200;45194 B14784.181;45307 B14784.201;45367 B14784.183;45437 B14784.202;45522 B14784.185;45522 B14784.203;45606 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14896
end

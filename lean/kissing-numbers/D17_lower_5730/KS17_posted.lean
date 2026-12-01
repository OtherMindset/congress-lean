/-
Kissing configuration in R^17 with 5730 points, symmetry-reduced kernel certificate: the theorem in
EuclideanSpace R (Fin 17). The vectors are those of Cohn and Li (arXiv:2411.04916) as published in the
"Dimension: 17" section of dimensions1-24.txt in H. Cohn's data set (DSpace at MIT, hdl 1721.1/153312;
file SHA-256 81733b15cbbb82eb73090afb80ce038a482e0e728c16d8472faa95ac4ffbee7c), whose integer rows,
with inner-product coefficients 1 (x16) and 2, are the records here (py/config.json). Known bound.

A record u stands for the vector with coordinates (p_i - m_i) / 3 for i < 16 and
(p_16 - m_16) sqrt 2 / 3 for i = 16 (`fileVec`). The kernel checked (decide +kernel, KS17_K, _E*, _C*,
_P*): the 5730 node keys are strictly increasing; every node's vector `dec key` equals a word in four
signed-permutation generators applied to one of 7 orbit representatives; every vector's images
under the four generators have keys in the tree; the representatives lie in the tree; and each
representative passes the pair test with each of the 5730 vectors (40,110 tests). `SymReduce.sym_reduce`
turns this into the pair test for all pairs.
Toolchain: leanprover/lean4:v4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import LongTable.P_mx4x3mdm_z58gk4
import LongTable.P_mx4x3qcd_ex5ao0
import LongTable.P_mx4x3ras_ovkgk4

namespace KS17

open InnerProductGeometry

/-! ### Keys -/

def valid (p m : Nat) : Prop :=
  (p = 0 ∧ m = 0) ∨ (p = 2 ∧ m = 0) ∨ (p = 3 ∧ m = 0) ∨ (p = 6 ∧ m = 0) ∨
    (p = 0 ∧ m = 2) ∨ (p = 0 ∧ m = 3) ∨ (p = 0 ∧ m = 6)

abbrev validV (u : V) : Prop := valid u.p0 u.m0 ∧ valid u.p1 u.m1 ∧ valid u.p2 u.m2 ∧ valid u.p3 u.m3 ∧ valid u.p4 u.m4 ∧ valid u.p5 u.m5 ∧ valid u.p6 u.m6 ∧ valid u.p7 u.m7 ∧ valid u.p8 u.m8 ∧ valid u.p9 u.m9 ∧ valid u.p10 u.m10 ∧ valid u.p11 u.m11 ∧ valid u.p12 u.m12 ∧ valid u.p13 u.m13 ∧ valid u.p14 u.m14 ∧ valid u.p15 u.m15 ∧ valid u.p16 u.m16

theorem valid_swap {p m : Nat} (h : valid p m) : valid m p := by
  unfold valid at *; omega

theorem valid_tp_tm (d : Nat) : valid (tp d) (tm d) := by
  match d with
  | 0 => unfold valid; decide
  | 1 => unfold valid; decide
  | 2 => unfold valid; decide
  | 3 => unfold valid; decide
  | 4 => unfold valid; decide
  | 5 => unfold valid; decide
  | 6 => unfold valid; decide
  | _ + 7 => unfold valid; simp [tp, tm]

theorem tp_dg {p m : Nat} (h : valid p m) : tp (dg p m) = p ∧ tm (dg p m) = m := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem cond_lt7 (b : Bool) (x y : Nat) (hx : x < 7) (hy : y < 7) : cond b x y < 7 := by
  cases b <;> assumption

theorem dg_lt (p m : Nat) : dg p m < 7 := by
  unfold dg
  repeat (first | apply cond_lt7 | decide)

theorem undigs_horner : ∀ ds : List Nat, (∀ d ∈ ds, d < 7) → undigs ds.length (horner ds) = ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : d < 7 := h d (List.mem_cons_self ..)
    have ih := undigs_horner ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, undigs, horner]
    have h1 : (d + 7 * horner ds) % 7 = d := by omega
    have h2 : (d + 7 * horner ds) / 7 = horner ds := by omega
    rw [h1, h2, ih]

theorem digs_lt (u : V) : ∀ d ∈ digs u, d < 7 := by
  intro d hd
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact dg_lt _ _

theorem dec_enc (u : V) (hv : validV u) : dec (enc u) = u := by
  have h := undigs_horner (digs u) (digs_lt u)
  have e : dec (enc u) = ofDigs (digs u) := by
    show ofDigs (undigs 17 (horner (digs u))) = ofDigs (digs u)
    rw [show (17 : Nat) = (digs u).length from rfl, h]
  rw [e]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hv
  cases u
  simp only [digs, ofDigs, V.mk.injEq]
  exact ⟨(tp_dg h0).1, (tp_dg h1).1, (tp_dg h2).1, (tp_dg h3).1, (tp_dg h4).1, (tp_dg h5).1, (tp_dg h6).1, (tp_dg h7).1, (tp_dg h8).1, (tp_dg h9).1, (tp_dg h10).1, (tp_dg h11).1, (tp_dg h12).1, (tp_dg h13).1, (tp_dg h14).1, (tp_dg h15).1, (tp_dg h16).1, (tp_dg h0).2, (tp_dg h1).2, (tp_dg h2).2, (tp_dg h3).2, (tp_dg h4).2, (tp_dg h5).2, (tp_dg h6).2, (tp_dg h7).2, (tp_dg h8).2, (tp_dg h9).2, (tp_dg h10).2, (tp_dg h11).2, (tp_dg h12).2, (tp_dg h13).2, (tp_dg h14).2, (tp_dg h15).2, (tp_dg h16).2⟩

theorem dec_valid (k : Nat) : validV (dec k) := by
  have e : dec k = ⟨tp (k % 7), tp (k / 7 % 7), tp (k / 7 / 7 % 7), tp (k / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tp (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k % 7), tm (k / 7 % 7), tm (k / 7 / 7 % 7), tm (k / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7), tm (k / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7)⟩ := rfl
  rw [e]
  exact ⟨valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _, valid_tp_tm _⟩

/-! ### The generators -/

theorem g1_P (u v : V) : dotP (g1 u) (g1 v) = dotP u v := by simp only [dotP, g1]; ring

theorem g1_M (u v : V) : dotM (g1 u) (g1 v) = dotM u v := by simp only [dotM, g1]; ring

theorem g1_inj : Function.Injective g1 :=
  Function.LeftInverse.injective (g := h1) (fun u => by cases u; rfl)

theorem g1_valid (u : V) (h : validV u) : validV (g1 u) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h6, h10, valid_swap h2, valid_swap h14, h5, h9, h1, h13, valid_swap h4, valid_swap h8, valid_swap h0, valid_swap h12, valid_swap h7, valid_swap h11, h3, h15, valid_swap h16⟩

theorem g2_P (u v : V) : dotP (g2 u) (g2 v) = dotP u v := by simp only [dotP, g2]; ring

theorem g2_M (u v : V) : dotM (g2 u) (g2 v) = dotM u v := by simp only [dotM, g2]; ring

theorem g2_inj : Function.Injective g2 :=
  Function.LeftInverse.injective (g := h2) (fun u => by cases u; rfl)

theorem g2_valid (u : V) (h : validV u) : validV (g2 u) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h9, valid_swap h11, h10, h8, h13, valid_swap h15, valid_swap h14, valid_swap h12, valid_swap h5, h7, h6, h4, h1, valid_swap h3, h2, h0, h16⟩

theorem g3_P (u v : V) : dotP (g3 u) (g3 v) = dotP u v := by simp only [dotP, g3]; ring

theorem g3_M (u v : V) : dotM (g3 u) (g3 v) = dotM u v := by simp only [dotM, g3]; ring

theorem g3_inj : Function.Injective g3 :=
  Function.LeftInverse.injective (g := h3) (fun u => by cases u; rfl)

theorem g3_valid (u : V) (h : validV u) : validV (g3 u) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h3, h1, h2, h0, h11, valid_swap h9, h10, valid_swap h8, valid_swap h15, valid_swap h13, valid_swap h14, valid_swap h12, valid_swap h7, h5, valid_swap h6, h4, valid_swap h16⟩

theorem g4_P (u v : V) : dotP (g4 u) (g4 v) = dotP u v := by simp only [dotP, g4]; ring

theorem g4_M (u v : V) : dotM (g4 u) (g4 v) = dotM u v := by simp only [dotM, g4]; ring

theorem g4_inj : Function.Injective g4 :=
  Function.LeftInverse.injective (g := h4) (fun u => by cases u; rfl)

theorem g4_valid (u : V) (h : validV u) : validV (g4 u) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h5, valid_swap h13, valid_swap h9, valid_swap h1, h6, valid_swap h14, valid_swap h10, valid_swap h2, h4, valid_swap h12, valid_swap h8, valid_swap h0, valid_swap h7, h15, h11, h3, valid_swap h16⟩


theorem gen_P (k : Nat) (u v : V) : dotP (gen k u) (gen k v) = dotP u v := by
  rcases k with _ | _ | _ | _ | _ | k
  · rfl
  · exact g1_P u v
  · exact g2_P u v
  · exact g3_P u v
  · exact g4_P u v
  · rfl

theorem gen_M (k : Nat) (u v : V) : dotM (gen k u) (gen k v) = dotM u v := by
  rcases k with _ | _ | _ | _ | _ | k
  · rfl
  · exact g1_M u v
  · exact g2_M u v
  · exact g3_M u v
  · exact g4_M u v
  · rfl

theorem gen_inj (k : Nat) : Function.Injective (gen k) := by
  rcases k with _ | _ | _ | _ | _ | k
  · exact Function.injective_id
  · exact g1_inj
  · exact g2_inj
  · exact g3_inj
  · exact g4_inj
  · exact Function.injective_id

/-! ### Search soundness -/

theorem find'_sound (ey : Nat) : ∀ t : T, find' ey t = true → ∃ e ∈ t.entries, e.1 = ey
  | .leaf, h => by simp [find'] at h
  | .node l k j c r, h => by
    simp only [find'] at h
    cases h1 : Nat.blt ey k <;> cases h2 : Nat.blt k ey <;> simp only [h1, h2, Bool.cond_true, Bool.cond_false] at h
    · refine ⟨(k, j, c), by simp [T.entries], ?_⟩
      rw [← Bool.not_eq_true, Nat.blt_eq] at h1 h2
      show k = ey
      omega
    · obtain ⟨e, he, h'⟩ := find'_sound ey r h
      exact ⟨e, by simp [T.entries, he], h'⟩
    · obtain ⟨e, he, h'⟩ := find'_sound ey l h
      exact ⟨e, by simp [T.entries, he], h'⟩
    · obtain ⟨e, he, h'⟩ := find'_sound ey l h
      exact ⟨e, by simp [T.entries, he], h'⟩

theorem find_sound (y : V) (ey : Nat) : ∀ t : T, find y ey t = true → ∃ e ∈ t.entries, dec e.1 = y
  | .leaf, h => by simp [find] at h
  | .node l k j c r, h => by
    simp only [find] at h
    cases h1 : Nat.blt ey k <;> cases h2 : Nat.blt k ey <;> simp only [h1, h2, Bool.cond_true, Bool.cond_false] at h
    · exact ⟨(k, j, c), by simp [T.entries], of_decide_eq_true h⟩
    · obtain ⟨e, he, h'⟩ := find_sound y ey r h
      exact ⟨e, by simp [T.entries, he], h'⟩
    · obtain ⟨e, he, h'⟩ := find_sound y ey l h
      exact ⟨e, by simp [T.entries, he], h'⟩
    · obtain ⟨e, he, h'⟩ := find_sound y ey l h
      exact ⟨e, by simp [T.entries, he], h'⟩

theorem mem_sl {x : V} : x ∈ sl ↔ ∃ e ∈ tree.entries, dec e.1 = x := by
  simp [sl]

theorem sl_valid {x : V} (hx : x ∈ sl) : validV x := by
  obtain ⟨e, -, rfl⟩ := mem_sl.mp hx
  exact dec_valid _

theorem key_mem {y : V} (hv : validV y) (h : find' (enc y) tree = true) : y ∈ sl := by
  obtain ⟨e, he, h1⟩ := find'_sound _ tree h
  exact mem_sl.mpr ⟨e, he, by rw [h1, dec_enc y hv]⟩

theorem nth_mem : ∀ (l : List V) (n : Nat) (r : V), nth l n = some r → r ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: _, 0, r, h => by simp [nth] at h; simp [h]
  | _ :: xs, n + 1, r, h => List.mem_cons_of_mem _ (nth_mem xs n r h)

/-! ### Facts from the kernel checks -/

theorem entry_facts {e : Nat × Nat × Nat} (he : e ∈ tree.entries) :
    (∃ r ∈ reps, dec e.1 = applyW (wordOf 8 e.2.2) r) ∧ enc (dec e.1) = e.1 ∧
      dotM (dec e.1) (dec e.1) = 0 ∧ dotP (dec e.1) (dec e.1) = 72 := by
  have h := List.all_eq_true.mp entries_all e he
  unfold chkEntry at h
  cases hn : nth reps e.2.1 with
  | none => rw [hn] at h; simp at h
  | some r =>
    rw [hn] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨⟨r, nth_mem _ _ _ hn, h.1.1.1⟩, h.1.1.2, h.1.2, h.2⟩

theorem sl_facts {x : V} (hx : x ∈ sl) : dotM x x = 0 ∧ dotP x x = 72 := by
  obtain ⟨e, he, rfl⟩ := mem_sl.mp hx
  exact ⟨(entry_facts he).2.2.1, (entry_facts he).2.2.2⟩

/-- The pair condition on records. -/
def ok (x y : V) : Prop := x ≠ y → okP (dotP x y) (dotM x y) 72 72 = true

theorem gen_maps (k : Nat) (x : V) (hx : x ∈ sl) : gen k x ∈ sl := by
  have hv := sl_valid hx
  have hc := List.all_eq_true.mp clos_all x hx
  simp only [closX, Bool.and_eq_true] at hc
  rcases k with _ | _ | _ | _ | _ | k
  · exact hx
  · exact key_mem (g1_valid x hv) hc.1.1.1
  · exact key_mem (g2_valid x hv) hc.1.1.2
  · exact key_mem (g3_valid x hv) hc.1.2
  · exact key_mem (g4_valid x hv) hc.2
  · exact hx

theorem all_pairs : ∀ x ∈ sl.toFinset, ∀ y ∈ sl.toFinset, ok x y := by
  refine SymReduce.sym_reduce sl.toFinset ok gen reps ?_ gen_inj ?_ ?_ ?_ ?_
  · intro k x hx
    rw [List.mem_toFinset] at hx ⊢
    exact gen_maps k x hx
  · intro k x y
    simp only [ok, gen_P, gen_M, (gen_inj k).ne_iff]
  · intro r hr
    have h := List.all_eq_true.mp repsIn_true r hr
    obtain ⟨e, he, h1⟩ := find_sound _ _ _ h
    exact List.mem_toFinset.mpr (mem_sl.mpr ⟨e, he, h1⟩)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := mem_sl.mp (List.mem_toFinset.mp hx)
    obtain ⟨r, hr, h⟩ := (entry_facts he).1
    exact ⟨r, hr, wordOf 8 e.2.2, h⟩
  · intro r hr y hy hne
    have h := List.all_eq_true.mp (List.all_eq_true.mp pairs_all y (List.mem_toFinset.mp hy)) r hr
    simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.resolve_right (fun h' => hne h'.symm)

/-! ### Real vectors -/

/-- Coordinates of the integer record; coordinate 16 carries sqrt 2. -/
noncomputable def cz (u : V) : Fin 17 → ℝ :=
  ![(u.p0 : ℝ) - u.m0, (u.p1 : ℝ) - u.m1, (u.p2 : ℝ) - u.m2, (u.p3 : ℝ) - u.m3, (u.p4 : ℝ) - u.m4, (u.p5 : ℝ) - u.m5, (u.p6 : ℝ) - u.m6, (u.p7 : ℝ) - u.m7, (u.p8 : ℝ) - u.m8, (u.p9 : ℝ) - u.m9, (u.p10 : ℝ) - u.m10, (u.p11 : ℝ) - u.m11, (u.p12 : ℝ) - u.m12, (u.p13 : ℝ) - u.m13, (u.p14 : ℝ) - u.m14, (u.p15 : ℝ) - u.m15, ((u.p16 : ℝ) - u.m16) * Real.sqrt 2]

noncomputable def realize (u : V) : EuclideanSpace ℝ (Fin 17) := WithLp.toLp 2 (cz u)

/-- The configuration's vector: the record divided by 3. -/
noncomputable def fileVec (u : V) : EuclideanSpace ℝ (Fin 17) := (3 : ℝ)⁻¹ • realize u

theorem inner_realize (u v : V) :
    inner ℝ (realize u) (realize v) = (dotP u v : ℝ) - (dotM u v : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [realize, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, Fin.sum_univ_zero, cz,
    dotP, dotM]
  simp
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (((u.p16 : ℝ) - u.m16) * ((v.p16 : ℝ) - v.m16)) * h2

theorem norm_sq_realize (u : V) (hu : dotM u u = 0) : ‖realize u‖ ^ 2 = (dotP u u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_realize, hu]
  simp

theorem realize_ne_zero (u : V) (hu : dotM u u = 0) (hp : 0 < dotP u u) : realize u ≠ 0 := by
  intro h
  have h2 := norm_sq_realize u hu
  rw [h, norm_zero] at h2
  have : (0 : ℝ) < (dotP u u : ℝ) := by exact_mod_cast hp
  linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

theorem two_inner_le (u v : V) (hu : dotM u u = 0) (hv : dotM v v = 0) (hu2 : dotP u u = 72)
    (hv2 : dotP v v = 72) (h : okP (dotP u v) (dotM u v) 72 72 = true) :
    2 * inner ℝ (realize u) (realize v) ≤ ‖realize u‖ * ‖realize v‖ := by
  have hnu := norm_sq_realize u hu
  have hnv := norm_sq_realize v hv
  rw [hu2] at hnu
  rw [hv2] at hnv
  have hx := norm_nonneg (realize u)
  have hy := norm_nonneg (realize v)
  have hxe : ‖realize u‖ * ‖realize v‖ = 72 := by
    have : (‖realize u‖ * ‖realize v‖) ^ 2 = 72 ^ 2 := by rw [mul_pow, hnu, hnv]; norm_num
    nlinarith [mul_nonneg hx hy]
  rw [inner_realize, hxe]
  unfold okP at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have : (dotP u v : ℝ) ≤ dotM u v := by exact_mod_cast h
    linarith
  · by_contra hc
    have hlt : dotM u v + 36 < dotP u v := by
      have : (dotM u v : ℝ) + 36 < dotP u v := by linarith
      exact_mod_cast this
    have h3 : 37 ≤ dotP u v - dotM u v := by omega
    have h4 : 37 * 37 ≤ (dotP u v - dotM u v) * (dotP u v - dotM u v) := Nat.mul_le_mul h3 h3
    omega

theorem angle_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : 2 * inner ℝ x y ≤ ‖x‖ * ‖y‖) : Real.pi / 3 ≤ angle x y := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have h0 := angle_nonneg x y
  have hcos : Real.cos (Real.pi / 3) < Real.cos (angle x y) :=
    Real.strictAntiOn_cos ⟨h0, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
  rw [cos_angle, Real.cos_pi_div_three] at hcos
  have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [lt_div_iff₀ hpos] at hcos
  linarith

theorem scale_pos : 0 < (3 : ℝ)⁻¹ := by norm_num

theorem fileVec_ne_zero (u : V) (hu : u ∈ sl) : fileVec u ≠ 0 := by
  obtain ⟨h1, h2⟩ := sl_facts hu
  exact smul_ne_zero (ne_of_gt scale_pos) (realize_ne_zero u h1 (by omega))

theorem angle_file (u v : V) (hu : u ∈ sl) (hv : v ∈ sl) (hne : u ≠ v) :
    Real.pi / 3 ≤ angle (fileVec u) (fileVec v) := by
  obtain ⟨hu1, hu2⟩ := sl_facts hu
  obtain ⟨hv1, hv2⟩ := sl_facts hv
  have h := all_pairs u (List.mem_toFinset.mpr hu) v (List.mem_toFinset.mpr hv) hne
  rw [fileVec, fileVec, angle_smul_left_of_pos _ _ scale_pos, angle_smul_right_of_pos _ _ scale_pos]
  exact angle_ge _ _ (realize_ne_zero u hu1 (by omega)) (realize_ne_zero v hv1 (by omega))
    (two_inner_le u v hu1 hv1 hu2 hv2 h)

/-! ### Distinctness and the count -/

theorem incr_pw : ∀ l : List Nat, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := incr_pw (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem keys_facts : (tree.entries.map fun e => e.1).Nodup ∧ tree.entries.length = 5730 := by
  have h := keysOK_true
  simp only [keysOK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨(incr_pw _ h.1).imp (fun h => ne_of_lt h), h.2⟩

theorem sl_nodup : sl.Nodup := by
  have e : sl = (tree.entries.map fun e => e.1).map dec := by rw [List.map_map]; rfl
  rw [e]
  refine List.Nodup.map_on ?_ keys_facts.1
  intro a ha b hb hab
  obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
  obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
  rw [← (entry_facts hea).2.1, ← (entry_facts heb).2.1, hab]

theorem sl_length : sl.length = 5730 := by
  rw [sl, List.length_map, keys_facts.2]

/-- The 5730 vectors. -/
noncomputable def C5730 : Finset (EuclideanSpace ℝ (Fin 17)) := (sl.map fileVec).toFinset

theorem map_nodup : (sl.map fileVec).Nodup := by
  refine List.Nodup.map_on ?_ sl_nodup
  intro x hx y hy hxy
  by_contra hne
  have h := angle_file x y hx hy hne
  rw [hxy, angle_self (fileVec_ne_zero y hy)] at h
  linarith [Real.pi_pos]

/-- Every vector of `C5730`: coordinates (p_i - m_i)/3 for i < 16 and (p_16 - m_16) sqrt 2 / 3. -/
theorem file_vectors (x : EuclideanSpace ℝ (Fin 17)) (hx : x ∈ C5730) :
    ∃ u ∈ sl, x = fileVec u := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact ⟨u, hu, rfl⟩

theorem C5730_props :
    C5730.card = 5730 ∧ (∀ x ∈ C5730, x ≠ 0) ∧
      ∀ x ∈ C5730, ∀ y ∈ C5730, x ≠ y → Real.pi / 3 ≤ angle x y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [C5730, List.toFinset_card_of_nodup map_nodup, List.length_map, sl_length]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact fileVec_ne_zero u hu
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact angle_file u v hu hv (fun h => hxy (h ▸ rfl))

/-- tau_17 >= 5730: there exist 5730 non-zero vectors in R^17 whose distinct pairs make an angle of at
least 60 degrees. -/
theorem tau17_ge_5730 :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 17)), C.card = 5730 ∧ (∀ x ∈ C, x ≠ 0) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Real.pi / 3 ≤ angle x y :=
  ⟨C5730, C5730_props⟩

end KS17

#print axioms KS17.tau17_ge_5730
#print axioms SymReduce.sym_reduce

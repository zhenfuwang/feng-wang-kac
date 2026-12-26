import FengWangKac.OrderedLogProduct
import FengWangKac.OrderedEnergy

/-!
# Polynomial weights for density and logarithmic derivatives

At each order the lower-order products have exactly the power of the
bracket needed for the induction. The constants count each occurrence
in the ordered product rule.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.Ordered
open HigherBernstein

variable {m : ℕ} {P A : ℝ} {f : Velocity → ℝ}

def LogBounds (m : ℕ) (A : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ I : Word, 0 < I.length → I.length ≤ m → ∀ v,
    |partialD I (logDensity f) v| ≤ A * bracket v ^ I.length

def DensityBounds (m : ℕ) (P : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ I : Word, I.length ≤ m → ∀ v,
    |partialD I f v| ≤ P * bracket v ^ I.length * f v

theorem LogBounds.mono {n : ℕ} (h : LogBounds m A f) (hn : n ≤ m) : LogBounds n A f :=
  fun I hp hi => h I hp (hi.trans hn)

theorem DensityBounds.tuple (h : DensityBounds m P f) (j : ℕ) (hj : j ≤ m)
    (I : Fin j → Fin 3) (v : Velocity) :
    |orderedD I f v| ≤ P * bracket v ^ j * f v := by
  simpa only [List.length_ofFn] using h (List.ofFn I) (by simpa using hj) v

private theorem terms_bound {g : Velocity → ℝ} {v : Velocity} (l : List Split)
    {B : ℝ} (hb : ∀ p ∈ l, |pair f g p v| ≤ B) :
    |terms f g l v| ≤ l.length * B := by
  induction l with
  | nil => simp [terms]
  | cons p l ih =>
    have ht := ih fun q hq => hb q (List.mem_cons_of_mem _ hq)
    change |pair f g p v + terms f g l v| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (hb p (by simp)) ht).trans_eq ?_)
    simp [add_mul,add_comm]

theorem logarithmic_error (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hp : ∀ v, 0 < f v) (hj : Jets (m+1) (logDensity f))
    (hl : LogBounds m A f) (hd : DensityBounds m P f)
    {I : Word} (hi : I.length = m) (i : Fin 3) (v : Velocity) :
    |partialD (I ++ [i]) f v - f v * partialD (I ++ [i]) (logDensity f) v| ≤
      2 ^ m * P * A * bracket v ^ (m+1) * f v := by
  rw [density_formula hp hj ((hj.density hp).mono (Nat.le_succ m)) hi.le,add_sub_cancel_left]
  have hv := bracket_pos v
  have hfv := hp v
  have hs : (splits I).length ≤ 2 ^ m := by
    have hh := splits_length I
    rw [hi] at hh
    omega
  have hs' : ((splits I).length : ℝ) ≤ 2 ^ m := by exact_mod_cast hs
  refine le_trans (terms_bound (B := P * A * bracket v ^ (m+1) * f v) _ ?_) ?_
  · intro p h
    obtain ⟨h₁,h₂⟩ := split_lengths h
    have he : p.1.length + (p.2 ++ [i]).length = m+1 := by
      simp only [List.length_append,List.length_singleton]; omega
    have hu := hl (p.2 ++ [i]) (by simp) (by omega) v
    rw [pair,← derivative_append,abs_mul]
    refine (mul_le_mul (hd _ (by omega) v) hu (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← he,pow_add]
    ring
  · exact (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq (by ring)

theorem density_bounds (m : ℕ) (hA : 0 ≤ A) :
    ∃ P > (0:ℝ), ∀ f, (∀ v, 0 < f v) → Jets m (logDensity f) →
      LogBounds m A f → DensityBounds m P f := by
  induction m with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro f hp _ _ I hi v
    have hz : I = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    simp [hz,abs_of_pos (hp v)]
  | succ m ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨P + A + 2 ^ m * P * A,by positivity,?_⟩
    intro f hp hj hl I hi v
    have hfv := hp v
    have hv := bracket_pos v
    have hd := h f hp (hj.mono (Nat.le_succ m)) (hl.mono (Nat.le_succ m))
    rcases hi.eq_or_lt with he|he
    · clear hi
      induction I using List.reverseRecOn with
      | nil => simp at he
      | append_singleton I i _ =>
        have hh : I.length = m := by simpa using he
        have hr := logarithmic_error hP.le hA hp hj (hl.mono (Nat.le_succ m)) hd hh i v
        have hb := hl (I ++ [i]) (by simp) he.le v
        rw [he] at hb ⊢
        have ht := abs_add_le (partialD (I ++ [i]) f v -
          f v * partialD (I ++ [i]) (logDensity f) v) (f v * partialD (I ++ [i]) (logDensity f) v)
        rw [sub_add_cancel,abs_mul (f v),abs_of_pos hfv] at ht
        linarith only [ht,hr,mul_le_mul_of_nonneg_left hb hfv.le,
          show 0 ≤ P * bracket v ^ (m+1) * f v by positivity]
    · refine (hd I (Nat.le_of_lt_succ he) v).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hA).trans (le_add_of_nonneg_right (by positivity)))
        (by positivity)) hfv.le

theorem log_bounds_step (hP : 0 ≤ P) (hA : 0 ≤ A) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ v, 0 < f v) (hj : Jets (m+1) (logDensity f))
    (hl : LogBounds m A f) (hd : DensityBounds m P f)
    (ht : ∀ I : Word, I.length = m+1 → ∀ v, |partialD I f v| ≤ B * bracket v ^ (m+1) * f v) :
    LogBounds (m+1) (A + B + 2 ^ m * P * A) f := by
  intro I hi hi' v
  have hfv := hp v
  have hv := bracket_pos v
  rcases hi'.eq_or_lt with he|he
  · clear hi hi'
    induction I using List.reverseRecOn with
    | nil => simp at he
    | append_singleton I i _ =>
      have hh : I.length = m := by simpa using he
      have hr := logarithmic_error hP hA hp hj hl hd hh i v
      have hb := ht (I ++ [i]) he v
      have hu := abs_sub (partialD (I ++ [i]) f v)
        (partialD (I ++ [i]) f v - f v * partialD (I ++ [i]) (logDensity f) v)
      rw [sub_sub_cancel,abs_mul,abs_of_pos hfv] at hu
      rw [he]
      apply le_of_mul_le_mul_left _ hfv
      linarith only [hu,hr,hb,show 0 ≤ A * bracket v ^ (m+1) * f v by positivity]
  · refine (hl I hi (Nat.le_of_lt_succ he) v).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right (by positivity))) (by positivity)

end FengWangKac.Ordered

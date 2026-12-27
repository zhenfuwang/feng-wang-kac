import FengWangKac.BoltzmannFixedIncrement

/-! # Cubic derivative energy and its quadratic increments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

def jetEnergy (h : Velocity → ℝ) (v : Velocity) :=
  ∑ I ∈ wordsThrough 3, partialD I h v ^ 2

def jetGap (h : Velocity → ℝ) (v w : Velocity) :=
  ∑ I ∈ wordsThrough 3, (partialD I h w - partialD I h v)^2

theorem jetEnergy_nonneg (h : Velocity → ℝ) (v : Velocity) : 0 ≤ jetEnergy h v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetGap_nonneg (h : Velocity → ℝ) (v w : Velocity) : 0 ≤ jetGap h v w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetEnergy_component (h : Velocity → ℝ) (hi : I.length ≤ 3) (v : Velocity) :
    |partialD I h v| ≤ √(jetEnergy h v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun I => partialD I h v ^ 2)
    (fun _ _ => sq_nonneg _) (mem_wordsThrough.mpr hi))

theorem jetGap_component (h : Velocity → ℝ) (hi : I.length ≤ 3) (v w : Velocity) :
    |partialD I h w - partialD I h v| ≤ √(jetGap h v w) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun I => (partialD I h w - partialD I h v)^2)
    (fun _ _ => sq_nonneg _) (mem_wordsThrough.mpr hi))

theorem jetGap_gradient (h : Velocity → ℝ) (hi : I.length ≤ 2) (v w : Velocity) :
    ‖fderiv ℝ (partialD I h) w - fderiv ℝ (partialD I h) v‖ ≤ 3 * √(jetGap h v w) := by
  refine basis_bound _ (fun i => ?_)
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
  exact jetGap_component h (I := i::I) (by simp; omega) v w

structure Cubic (h : Velocity → ℝ) (m L : ℝ) : Prop where
  floor_pos : 0 < m
  one : 1 ≤ L
  lower : ∀ v, m ≤ h v
  smooth : ContDiff ℝ 3 h
  bound : ∀ I : Word, I.length ≤ 3 → ∀ v, |partialD I h v| ≤ L

structure FirstBound (A : Velocity → ℝ) (L : ℝ) : Prop extends SupBound A L where
  regular : ContDiff ℝ 1 A
  first : ∀ v, ‖fderiv ℝ A v‖ ≤ L

theorem FirstBound.increment (h : FirstBound A L) (v w : Velocity) :
    |A v - A w| ≤ L*‖v-w‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.regular.differentiable le_rfl z) (fun z _ => h.first z)
    (mem_univ w) (mem_univ v)

namespace Cubic

theorem pos (hc : Cubic h m L) : 0 < L := zero_lt_one.trans_le hc.one

theorem profile_pos (hc : Cubic h m L) (v : Velocity) : 0 < h v :=
  hc.floor_pos.trans_le (hc.lower _)

theorem word_regular (hc : Cubic h m L) (hi : I.length + k ≤ 3) :
    ContDiff ℝ k (partialD I h) :=
  word_contDiff (n := 3) (by simpa using hc.smooth) hi

theorem sup (hc : Cubic h m L) (hi : I.length ≤ 3) : SupBound (partialD I h) L :=
  ⟨(hc.word_regular (I := I) (k := 0) (by omega)).continuous,hc.bound _ hi⟩

theorem sup_nine (hc : Cubic h m L) (hi : I.length ≤ 3) : SupBound (partialD I h) (9*L) :=
  ⟨(hc.sup hi).continuous,fun v => (hc.bound _ hi v).trans (by linarith [hc.one])⟩

theorem first_bound (hc : Cubic h m L) (hi : I.length ≤ 2) :
    FirstBound (partialD I h) (9*L) := by
  refine ⟨hc.sup_nine (by omega),?_,?_⟩
  · simpa using hc.word_regular (k := 1) (I := I) (by omega)
  intro v
  refine (first_basis_bound (C := L) ?_).trans (by linarith [hc.one])
  exact fun i => hc.bound (i::I) (by simp; omega) v

theorem test (hc : Cubic h m L) (hi : I.length ≤ 1) : TestBound (partialD I h) (9*L) := by
  have hd : ContDiff ℝ 2 (partialD I h) := by
    simpa using hc.word_regular (k := 2) (I := I) (by omega)
  have hr := hc.first_bound (I := I) (by omega)
  refine ⟨hr.nonneg,hd,fun v => (Real.norm_eq_abs _).trans_le (hr.bound v),hr.first,fun v => ?_⟩
  refine (second_basis_bound hd (C := L) ?_).trans_eq (by ring)
  exact fun i j => hc.bound (i::j::I) (by simp; omega) v

theorem gap_continuous (hc : Cubic h m L) (v : Velocity) : Continuous (jetGap h v) := by
  unfold jetGap
  exact continuous_finset_sum _ fun I hi =>
    (((hc.sup (mem_wordsThrough.mp hi)).continuous).sub continuous_const).pow 2

theorem gap_bound (hc : Cubic h m L) (v w : Velocity) :
    jetGap h v w ≤ (wordsThrough 3).card * (2*L)^2 := by
  refine (Finset.sum_le_sum (g := fun _ => (2*L)^2) (s := wordsThrough 3) ?_).trans_eq ?_
  · intro I hi
    have he := hc.bound I (mem_wordsThrough.mp hi)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      ((add_le_add (he w) (he v)).trans_eq (by ring))) _
  simp

end Cubic

end FengWangKac.Boltzmann

import FengWangKac.BoltzmannShellPool

/-! # Uniform variance hypotheses for localization at the fourth root of the radius -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

theorem expected_of_rows [IsProbabilityMeasure μ] {J : Pair → ℝ}
    (hm : Measurable J) (hp : ∀ p, 0 ≤ J p) (he : ∀ v, Expected μ (fun w => J (v,w)) A) :
    Expected (μ.prod μ) J A := by
  have hx : Integrable J (μ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun v =>
      (he v).integrable,?_⟩
    refine (integrable_const A).mono' (hm.stronglyMeasurable.norm.integral_prod_right' (ν := μ)).aestronglyMeasurable ?_
    filter_upwards with v
    simp only [fun p => Real.norm_of_nonneg (hp p)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hp _)]
    exact (he v).le
  refine ⟨hx,?_⟩
  rw [integral_prod _ hx]
  refine (integral_mono hx.integral_prod_left (integrable_const A) (fun v => (he v).le)).trans_eq ?_
  simp

def localizedFactor (a m L B : ℝ) :=
  shellVariance a m L B + 4*sparseFactor a m L B

theorem localizedFactor_nonneg (ha : 0 < a) (hL : 0 < L) (m B : ℝ) :
    0 ≤ localizedFactor a m L B :=
  add_nonneg (shellVariance_nonneg ha hL _ _)
    (mul_nonneg (by norm_num) (sparseFactor_nonneg _ _ _ _))

theorem SoftPart.scaled_variance_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : 0 < r) (hu : r ≤ 1) (v : Velocity) :
    Expected (hf.density.law : Measure Velocity)
      (fun w => (r⁻¹ * centered W f (v,w))^2) (localizedFactor a m L b.betaTwo) := by
  have ht := (h.shell_row_of_input hs hf (by positivity) (pow_le_one₀ hr.le hu) v).scale
    (sq_nonneg r⁻¹)
  simp only [mul_pow]
  refine ht.trans (le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sparseFactor_nonneg _ _ _ _))))
  rw [show (r⁻¹)^2 * (shellVariance a m L b.betaTwo*r^4) =
      shellVariance a m L b.betaTwo*r^2 by field_simp]
  exact mul_le_of_le_one_right (shellVariance_nonneg hf.temperature hf.bound_pos m _)
    (pow_le_one₀ hr.le hu)

theorem SoftPart.scaled_hypotheses_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : 0 < r) (hu : r ≤ 1) (hn : 0 < n) :
    let U := fun p => r⁻¹ * centered W f p
    let μ := (hf.density.law : Measure Velocity)
    let A := localizedFactor a m L b.betaTwo
    Centered μ U ∧ Expected (μ.prod μ) (fun z => U z ^ 2) A ∧
      (∀ V : Configuration n, ∑ i, rowSquare μ U (V i) ≤ A*n) ∧
      (∀ V ∈ sparse (n := n) (r^4) (r^10), ∀ Ξ ∈ sparse (r^4) (r^10),
        pool U (V,Ξ) ≤ A*(n:ℝ)^2) := by
  intro U μ A
  have hc := scaled_center (centered_law (pairIntegrable_of_bounded h.bounded
    hf.density.integrable) hf.density hf.continuous.measurable) r⁻¹
  have he := h.scaled_variance_of_input hs hf hr hu
  refine ⟨hc,expected_of_rows (hc.measurable.pow_const 2) (fun _ => sq_nonneg _) he,?_,?_⟩
  · intro V
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (he (V i)).le).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,A]
  intro V hV Ξ hΞ
  exact (h.scaled_pool_of_input hs hf hr hu hn hV hΞ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (shellVariance_nonneg hf.temperature hf.bound_pos m _)) (sq_nonneg _))

theorem SoftPart.scaled_variance (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : 0 < r) (hu : r ≤ 1) (v : Velocity) :
    Expected (hf.density.law : Measure Velocity)
      (fun w => (r⁻¹ * centered W f (v,w))^2) (localizedFactor a m L b.betaTwo) :=
  SoftPart.scaled_variance_of_input h hs (hf.shellInput h) hr hu v

theorem SoftPart.scaled_hypotheses (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : 0 < r) (hu : r ≤ 1) (hn : 0 < n) :
    let U := fun p => r⁻¹ * centered W f p
    let μ := (hf.density.law : Measure Velocity)
    let A := localizedFactor a m L b.betaTwo
    Centered μ U ∧ Expected (μ.prod μ) (fun z => U z ^ 2) A ∧
      (∀ V : Configuration n, ∑ i, rowSquare μ U (V i) ≤ A*n) ∧
      (∀ V ∈ sparse (n := n) (r^4) (r^10), ∀ Ξ ∈ sparse (r^4) (r^10),
        pool U (V,Ξ) ≤ A*(n:ℝ)^2) :=
  SoftPart.scaled_hypotheses_of_input h hs (hf.shellInput h) hr hu hn

end FengWangKac.Boltzmann

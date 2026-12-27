import FengWangKac.BoltzmannWeakBobylev
import FengWangKac.BoltzmannNormComparison

/-! # Second-order Fourier comparison for two kernels with a common cutoff part -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

variable {M' : ℝ}

theorem MaxwellWeak.nonnegative (h : MaxwellWeak b m M) : 0 ≤ M :=
  (temperature_nonneg _).trans (h.bound _ le_rfl)

def quadraticCost (b b₁ b₂ : Angular) (M M' : ℝ) :=
  96 * (M*(b₁.betaTwo-b.betaTwo) + M'*(b₂.betaTwo-b.betaTwo))

theorem MaxwellWeak.rate_approximation (h : MaxwellWeak b₁ m M)
    (hf : b₁.Folded) (hl : ∀ s, b s ≤ b₁ s) (ht : 0 ≤ t) (ξ : Velocity) :
    ‖fourierRate b₁ (m t) ξ-fourierRate b (m t) ξ‖ ≤
      96*M*(b₁.betaTwo-b.betaTwo)*‖ξ‖^2 := by
  haveI := h.prob t ht
  refine (fourierRate_error hf hl (h.energy _ ht) ξ).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.bound _ ht) (by norm_num))
      (sub_nonneg.mpr (Angular.beta_mono hl))) (sq_nonneg _)

/-- Compare two solutions with a common cutoff collision operator. Neither
angular mass away from the common part needs to be finite. -/
theorem MaxwellWeak.quadratic_comparison (h : MaxwellWeak b₁ m M) (h' : MaxwellWeak b₂ m' M')
    (hf : b₁.Folded) (hf' : b₂.Folded) (hb : b.Cutoff)
    (hl : ∀ s, b s ≤ b₁ s) (hl' : ∀ s, b s ≤ b₂ s)
    (hA : 0 ≤ A) (h₀ : ∀ ξ, ‖fourier (m 0) ξ - fourier (m' 0) ξ‖ ≤ A*‖ξ‖^2)
    (hT : 0 ≤ T) (ξ : Velocity) :
    ‖fourier (m T) ξ - fourier (m' T) ξ‖ ≤
      (A+quadraticCost b b₁ b₂ M M'*T)*‖ξ‖^2 := by
  let D := quadraticCost b b₁ b₂ M M'
  have hD : 0 ≤ D := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg h.nonnegative (sub_nonneg.mpr (Angular.beta_mono hl)))
      (mul_nonneg h'.nonnegative (sub_nonneg.mpr (Angular.beta_mono hl'))))
  refine norm_comparison (Z := fun s η => fourier (m s) η-fourier (m' s) η)
    (P := fun s η => (A+D*s)*‖η‖^2) (D := 2) hb.mass_pos.le hT
    (fun η => (h.fourier_time hT η).sub (h'.fourier_time hT η))
    (fun _ => by fun_prop) (by simpa using h₀) ?_ ?_ ξ
  · intro s hs η
    haveI := h.prob s hs.1
    haveI := h'.prob s hs.1
    exact ⟨(norm_sub_le _ _).trans ((add_le_add (fourier_norm η) (fourier_norm η)).trans_eq
      (by norm_num)),mul_nonneg (add_nonneg hA (mul_nonneg hD hs.1)) (sq_nonneg _)⟩
  intro s hs U hu η
  haveI := h.prob s hs.1.le
  haveI := h'.prob s hs.1.le
  let R := fourierRate b₁ (m s) η - fourierRate b (m s) η
  let R' := fourierRate b₂ (m' s) η - fourierRate b (m' s) η
  let G := fun μ : Measure Velocity => transformedGain b (fourier μ) (fourier μ) η
  have hp : HasDerivAt (fun t => (A+D*t)*‖η‖^2) (D*‖η‖^2) s := by
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul D).const_add A).mul_const (‖η‖^2)
  refine ⟨b.mass • (G (m s)-G (m' s)) + (R-R'),_,?_,hp,?_⟩
  · convert (h.bobylev hf hs.1 η).sub (h'.bobylev hf' hs.1 η) using 1
    unfold R R' G
    rw [fourierRate_cutoff hb,fourierRate_cutoff hb]
    simp only [smul_sub]
    abel
  have he := quadratic_gain hb fourier_continuous fourier_continuous fourier_norm fourier_norm hu η
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hb.mass_pos.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left he hb.mass_pos.le)
    ((norm_sub_le R R').trans (add_le_add (h.rate_approximation hf hl hs.1.le η)
      (h'.rate_approximation hf' hl' hs.1.le η)))).trans_eq ?_
  unfold D quadraticCost
  ring

end FengWangKac.Boltzmann

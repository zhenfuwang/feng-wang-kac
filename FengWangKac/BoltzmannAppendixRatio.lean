import FengWangKac.BoltzmannAppendixOrbitExistence

/-! # Uniform bounds on derivatives relative to the Gaussian quotient at fixed cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem Orbit.profile_bounds (h : Orbit b γ u T s) :
    ∃ K L R c, 0 < K ∧ 1 ≤ L ∧ 0 ≤ R ∧ 0 < c ∧
      ∀ t ∈ Icc (0:ℝ) T, Guard 2 (profile s (u t)) K L R ∧
        ∀ v, c * tail 8 v ≤ profile s (u t) v := by
  obtain ⟨K,L,R,hg⟩ := h.control
  obtain ⟨c,hc,hl⟩ := h.lower
  have hp := unitScale_pos h.parameter
  refine ⟨unitScale s*K,L,R,unitScale s*c,mul_pos hp hg.amplitude,hg.scale,hg.radius,
    mul_pos hp hc,fun t ht => ?_⟩
  have he : profile s (u t) = fun v => unitScale s * normalized s u t v := by
    funext v
    rw [normalized,quotient,mul_inv_cancel_left₀ hp.ne']
  rw [he]
  exact ⟨by simpa only [abs_of_pos hp] using (hg.guard t ht).scale (unitScale s),
    fun v => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl _ ht v) hp.le⟩

def RelativeCap (f : Velocity → ℝ) (M : ℝ) : Prop :=
  (∀ v, ‖fderiv ℝ f v‖ ≤ M * f v) ∧
    ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ M * f v

theorem Guard.relative (hg : Guard 2 f K L R) (hl : 1 ≤ L)
    (hc : 0 < c) (hf : ∀ v, c*tail 8 v ≤ f v) : RelativeCap f (9*K*L*L*R/c) := by
  have hk := hg.cap.nonneg
  have h₀ := zero_le_one.trans hl
  have hr := hg.cap.radius
  have hu (v) : 9*K*L*L*shield R v ≤ 9*K*L*L*R/c*f v := by
    refine (mul_le_mul_of_nonneg_left (shield_tail R v) (by positivity :
      0 ≤ 9*K*L*L)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf v) (by positivity : 0 ≤ 9*K*L*L*R/c))
    exact le_of_eq (by field_simp)
  constructor
  · intro v
    refine (hg.first v).trans (le_trans ?_ (hu v))
    have hh := mul_nonneg (mul_nonneg hk h₀) (shield_nonneg hr v)
    linarith only [hh,le_mul_of_one_le_right hh hl]
  intro v
  exact (hg.second v).trans ((le_of_eq (by ring)).trans (hu v))

theorem Orbit.relative (h : Orbit b γ u T s) :
    ∃ M ≥ 0, ∀ t ∈ Icc (0:ℝ) T, RelativeCap (profile s (u t)) M := by
  obtain ⟨K,L,R,c,hk,hl,hr,hc,he⟩ := h.profile_bounds
  exact ⟨9*K*L*L*R/c,by positivity,fun _ ht => (he _ ht).1.relative hl hc (he _ ht).2⟩

theorem Orbit.profile_input (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T)
    (hb : ∀ v, profile s (u t) v ≤ B) : Input (profile s (u t)) B := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := h.profile_bounds
  have hi := (he _ ht).1.cap
  exact ⟨hi.continuous,fun v => mul_nonneg (exp_pos _).le (h.positive ht v).le,hb,hi.integrable⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann

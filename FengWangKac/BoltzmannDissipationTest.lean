import FengWangKac.BoltzmannMomentShift

/-! # Bounding an observable drift by entropy dissipation and its squared change -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

namespace Jump

variable {Ω : Type} [MeasurableSpace Ω] {π₁ : Measure Ω} {J₀ : Jump π₁}
  {P₀ G₀ φ₀ : Ω → ℝ}

def driftTerm (J₀ : Jump π₁) (P₀ φ₀ : Ω → ℝ) (z : Ω × Direction) :=
  P₀ z.1 * J₀.move φ₀ z

def squareTerm (J₀ : Jump π₁) (P₀ φ₀ : Ω → ℝ) (z : Ω × Direction) :=
  P₀ z.1 * J₀.move φ₀ z ^ 2

theorem paired_drift (J₀ : Jump π₁) (φ₀ : Ω → ℝ) (s : ℝ)
    (hg : ∀ v, 0 < G₀ v) (he : ∀ z, G₀ (J₀.target z) = G₀ z.1)
    (z : Ω × Direction) (hx : 0 ≤ P₀ z.1) (hy : 0 ≤ P₀ (J₀.target z))
    (hs : 0 < P₀ z.1 ↔ 0 < P₀ (J₀.target z)) :
    J₀.logFlux P₀ G₀ z + s * J₀.driftTerm P₀ φ₀ z +
      (J₀.logFlux P₀ G₀ (J₀.flip z) + s * J₀.driftTerm P₀ φ₀ (J₀.flip z)) ≤
      s^2 * J₀.squareTerm P₀ φ₀ z + s^2 * J₀.squareTerm P₀ φ₀ (J₀.flip z) := by
  have ht : (J₀.flip z).1 = J₀.target z := rfl
  simp only [logFlux,likelihood,driftTerm,squareTerm,move,target_flip,ht,he,
    div_div_div_cancel_right₀ (hg _).ne']
  rcases hx.eq_or_lt with hz|hp
  · have hq : P₀ (J₀.target z) = 0 :=
      le_antisymm (not_lt.mp (mt hs.mpr (not_lt.mpr hz.ge))) hy
    simp [hq,← hz]
  have hq := hs.mp hp
  have hh := log_flux_square hp hq (-(s*(φ₀ (J₀.target z) - φ₀ z.1)))
  rw [log_div hq.ne' hp.ne'] at hh
  rw [log_div hq.ne' hp.ne',log_div hp.ne' hq.ne']
  linarith only [hh]

theorem FiniteTerms.test_dissipation [SFinite π₁] (h : J₀.FiniteTerms P₀ G₀)
    (hf : ∀ᵐ a ∂π₁, 0 ≤ P₀ a) (hg : ∀ a, 0 < G₀ a)
    (he : ∀ z, G₀ (J₀.target z) = G₀ z.1)
    (hi : Integrable (J₀.driftTerm P₀ φ₀) J₀.law)
    (hj : Integrable (J₀.squareTerm P₀ φ₀) J₀.law) (s : ℝ) :
    s * (∫ x, P₀ x * J₀.generator φ₀ x ∂π₁) ≤
      (∫ z, J₀.costFlux P₀ G₀ z ∂J₀.law) + s^2 * (∫ z, J₀.squareTerm P₀ φ₀ z ∂J₀.law) := by
  have hm := h.balance hg
  simp only [excessFlux,he,div_self (hg _).ne',sub_self,mul_zero,integral_zero] at hm
  have hu := flip_mono (h.logarithm.add'' (hi.const_mul s)) (hj.const_mul (s^2))
  rw [integral_add h.logarithm (hi.const_mul s),integral_const_mul,integral_const_mul] at hu
  rw [test_generator (f := φ₀) (g := P₀) hi]
  refine le_trans (b := -(∫ z, J₀.logFlux P₀ G₀ z ∂J₀.law) + s^2 *
      (∫ z, J₀.squareTerm P₀ φ₀ z ∂J₀.law)) ?_ (by linarith only [hm])
  rw [add_comm (-_),← sub_eq_add_neg,le_sub_iff_add_le']
  apply hu
  filter_upwards [J₀.ae_first hf,J₀.ae_target hf,h.support,
    J₀.balanced.quasiMeasurePreserving.ae h.support] with z hx hy hs hs'
  exact J₀.paired_drift φ₀ s hg he z hx hy ⟨hs,fun hp => by
    simpa only [J₀.target_flip] using hs' hp⟩

end Jump

end FengWangKac.Boltzmann

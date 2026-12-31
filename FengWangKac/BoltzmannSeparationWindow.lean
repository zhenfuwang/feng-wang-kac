import FengWangKac.BoltzmannSeparationSplit

/-! # Payment for a growing local kernel and a separate pair tail -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Separation
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

def Split (W : Rate) (g : Velocity → ℝ) (n : ℕ) (a R A : ℝ) : Prop :=
  ∃ (D₀ : Event → ℝ) (K₀ K₁ : Pair → ℝ) (h : Velocity → ℝ) (hg : PositiveDensity g),
    Charge g D₀ ∧ Components (hg.law : Measure Velocity) n a R A (adjusted W D₀ g) K₀ K₁ h

def payment (a : ℝ) (J : ℝ → ℝ) (e₀ : ℕ → ℝ → ℝ) (r n : ℕ) (t : ℝ) :=
  J t * rateCost a n (2*r) + (16*(n:ℝ)^2) * e₀ n t

structure Bound (W : Rate) (u : ℝ → Velocity → ℝ) (s T a : ℝ)
    (J : ℝ → ℝ) (e₀ : ℕ → ℝ → ℝ) : Prop where
  saving : 0 < a
  finite : IntegrableOn J (Ioc 0 (T-s))
  positive : ∀ t, 0 ≤ J t
  error : ∀ n, IntegrableOn (e₀ n) (Ioc 0 (T-s))
  nonneg : ∀ n t, 0 ≤ e₀ n t
  small : Fast logSize (fun n => accumulated (e₀ n) (T-s))
  split : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)),
    Split W (u (t+s)) n a (J t) (e₀ n t)

theorem Split.pay (he : Split W g n a R A) (hm : Measurable g)
    (hn : 2 ≤ n) (hr : 0 ≤ R) (r : ℕ) :
    ∃ D₀, Charge g D₀ ∧ Dissipative.excessCost W D₀ g n (r * (2050*R)) ≤
      R * (rateCost a n (2*r)) + (16*(n:ℝ)^2)*A := by
  obtain ⟨D₀,K₀,K₁,h,hg,hD,hc⟩ := he
  have hb := (hc.estimate hn hr (by positivity : 0 ≤ 2*(r:ℝ))
    (adjusted_measurable hg hm W hD)).le
  rw [tensor_law hg] at hb
  refine ⟨D₀,hD,?_⟩
  rw [Dissipative.excessCost,show (r:ℝ)*(2050*R) = R*(1025*(2*r)) by ring]
  exact hb

theorem Bound.pay (he : Bound W u s T a J e₀) (r n : ℕ) :
    Expected (volume.restrict (Ioc 0 (T-s))) (payment a J e₀ r n)
      (accumulated J (T-s) * (rateCost a n (2*r)) +
        (16*(n:ℝ)^2) * accumulated (e₀ n) (T-s)) := by
  have hi := he.finite.mul_const (rateCost a n (2*r))
  have hj := (he.error n).const_mul (16*(n:ℝ)^2)
  refine ⟨hi.add hj,?_⟩
  unfold payment
  rw [integral_add hi hj,integral_mul_const,integral_const_mul]
  exact le_rfl

theorem Bound.pay_nonneg (he : Bound W u s T a J e₀) (r n : ℕ) (t : ℝ) :
    0 ≤ payment a J e₀ r n t := by
  exact add_nonneg (mul_nonneg (he.positive t) (rate_nonneg a n _))
    (mul_nonneg (by positivity) (he.nonneg n t))

end Continuation.Fluctuation.Separation
end FengWangKac.Boltzmann

import FengWangKac.BoltzmannStaticPoint

/-! # Uniform optimization of a moment cutoff near zero -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}
variable {P₃ : (Configuration (n-j₀) → ℝ) → ℝ}
variable {r₀ N₀ : ℕ} {F₁ : Configuration k₁ → ℝ} {U₁ : ∀ k, ℝ → Configuration k → ℝ}
open Continuation.Partial.Smoothing Appendix Appendix.ClassicalUpgrade
open EntropySupport KacFisherPropagation
variable {S₁ : Scheme b γ f} {ρ₀ : ℕ → ℕ}
variable {A₁ : Mixture b γ f I U₁}
open Renewal.Sampling
variable {p₁ p₂ : ℝ} {H₀ : ℕ → ℝ → ℝ} {Q : ℝ → ℝ → Prop}

def fraction (m : ℕ) : ℝ := m / ((m:ℝ)+1)

theorem fraction_pos (hm : 0 < m) : 0 < fraction m := by unfold fraction; positivity

theorem optimum (hm : 0 < m) (hx : x₀ ∈ Icc (0:ℝ) 1)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ K*((R^m)⁻¹ + R*x₀) < 2*K*x₀^(fraction m) + ε := by
  rcases hx.1.eq_or_lt with he|he
  · subst x₀
    let R := 1 + K/ε
    have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
    refine ⟨R,hR,?_⟩
    have ha : K/ε < R^m :=
      (lt_add_of_pos_left _ zero_lt_one).trans_le (le_self_pow₀ hR hm.ne')
    rw [Real.zero_rpow (fraction_pos hm).ne',mul_zero,mul_zero,add_zero,zero_add,
      ← div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hε).mp ha
  let a : ℝ := 1 / ((m:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hu : 1 ≤ x₀^(-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he hx.2 (neg_nonpos.mpr ha.le)
  refine ⟨x₀^(-a),hu,?_⟩
  have h₁ : ((x₀^(-a))^m)⁻¹ = x₀^(fraction m) := by
    rw [← Real.rpow_mul_natCast he.le,← Real.rpow_neg he.le]
    congr 1
    unfold fraction a
    ring
  have h₂ : x₀^(-a)*x₀ = x₀^(fraction m) := by
    rw [← Real.rpow_add_one he.ne']
    congr 1
    unfold fraction a
    field_simp
    ring
  rw [h₁,h₂]
  linarith

theorem finitely_many (hm : 0 < m) (hK : 0 < K) (hε : 0 < ε) :
    ∃ A : Finset (Ici (1:ℝ)), ∀ x ∈ Icc (0:ℝ) 1, ∃ R ∈ A,
      K*(((R:ℝ)^m)⁻¹ + R*x) < 2*K*x^(fraction m) + ε := by
  let O (R : Ici (1:ℝ)) := {x : ℝ | K*(((R:ℝ)^m)⁻¹ + R*x) < 2*K*x^(fraction m) + ε}
  have ho (R) : IsOpen (O R) := by
    have hx := Real.continuous_rpow_const (fraction_pos hm).le
    exact isOpen_lt (by fun_prop) ((continuous_const.mul hx).add continuous_const)
  have hc : Icc (0:ℝ) 1 ⊆ ⋃ R, O R := by
    intro x hx
    obtain ⟨R,hR,h⟩ := optimum hm hx hK hε
    exact mem_iUnion.mpr ⟨⟨R,hR⟩,h⟩
  obtain ⟨A,hA⟩ := isCompact_Icc.elim_finite_subcover O ho hc
  refine ⟨A,fun x hx => ?_⟩
  obtain ⟨R,hR,hr⟩ := mem_iUnion₂.mp (hA hx)
  exact ⟨R,hR,hr⟩

end Static
end Late
end FengWangKac.Boltzmann

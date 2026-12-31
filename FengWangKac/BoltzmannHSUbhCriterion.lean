import FengWangKac.BoltzmannHSUbhScale

/-! # An inverse-potential condition along one weak reference solution -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

def turnPrice (b : Angular) (A κ K : ℝ) :=
  splitPrice A κ K * ∫ s, s^(splitExponent A κ) ∂angleMeasure b

theorem turnPrice_nn (hb : b.Folded) (A κ : ℝ) (hK : 0 ≤ K) :
    0 ≤ turnPrice b A κ K :=
  mul_nonneg (splitPrice_nn hK A κ) (integral_nonneg_of_ae
    ((angleMeasure_range hb).mono fun _ hs => Real.rpow_nonneg hs.1.le _))

theorem potential_turns (H : S.Limit φ u) (ht : 0 ≤ t)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hA : A = -γ-2) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hν : ν₀ < splitExponent A κ) (hL : 0 < L) (hI : Fisher.information f ≤ K)
    (hp : PotentialBound (-2-κ) (u t) (K*L^κ)) :
    Turns b γ (u t) (turnPrice b A κ K * L^A) := by
  intro w
  refine ⟨fun s => splitPrice A κ K * L^A * s^(splitExponent A κ),
    ⟨(hb.moment hν).const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,turnPrice]
    exact le_of_eq (by ring)
  exact (angleMeasure_range hb.folded).mono fun s hs =>
    bend_potential H ht hA hκ he hu hL hI (hp w) hs

/-- A local-in-time control of the inverse potential of the reference. -/
def PotentialControl (A κ : ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ T ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ Z : ℝ → ℝ,
    IntegrableOn (fun r => (Z r)^A) (Ioc 0 T) ∧
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), 0 < Z r ∧ PotentialBound (-2-κ) (u r) (K*(Z r)^κ)

theorem PotentialControl.rows (hp : PotentialControl A κ u) (H : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hA : A = -γ-2) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hν : ν₀ < splitExponent A κ) : Rows b γ u := by
  intro T hT
  obtain ⟨K,hK,Z,hi,hh⟩ := hp T hT
  let M := max K (Fisher.information f)
  have hM : 0 ≤ M := hK.trans (le_max_left _ _)
  refine ⟨fun r => turnPrice b A κ M * Z r^A,hi.const_mul _,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with t ht h
  have hp' : PotentialBound (-2-κ) (u t) (M*(Z t)^κ) :=
    fun w => (ht.2 w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg ht.1.le _))
  have hm := potential_turns H h.1.le hb hA hκ he hu hν ht.1 (le_max_right _ _) hp'
  exact ⟨mul_nonneg (turnPrice_nn hb.folded _ _ hM) (Real.rpow_nonneg ht.1.le _),
    Eventually.of_forall fun m => hm.row_bound (approximate_bounded hb.folded S.soft m)
      hb.folded S.soft (H.density _ h.1.le) (fraction_range m).1⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison

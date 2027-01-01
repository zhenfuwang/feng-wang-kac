import FengWangKac.BoltzmannStaticEvolution

/-! # Approximation of the entropy path by a single hierarchy on each compact time interval -/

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

theorem envelope (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ T ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ (ρ₀ : ℕ → ℕ) (U : ∀ k, ℝ → Configuration k → ℝ),
        Marginal.Limit (particles hf.slice hb.folded hγ) ρ₀ U ∧
        ∃ A : Mixture b γ f (√(Fisher.information f)) U, ∀ t ∈ Icc (0:ℝ) T,
          entropyAt (particles hf.slice hb.folded hγ) u n t ≤
            K * ((R^m)⁻¹ + R * mixtureGap A u t) + ε := by
  obtain ⟨K,hK,hc⟩ := kinetic hl hf hb hν hγ hg hd m
  have hz := chain hf.slice hb hν hγ hg hd
  refine ⟨K,hK,fun R hR T ε hε => ?_⟩
  obtain ⟨δ,hδ,k,_,N,hN⟩ := hc R hR ε hε
  by_contra hx
  obtain ⟨ψ,hψ,hx⟩ := extraction_of_frequently_atTop (not_eventually.mp hx)
  obtain ⟨ρ,hρ,U,hu⟩ := hz.compact (datum_energy hf) hψ
  obtain ⟨A⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
    S₁.soft S₁.base (fun _ ht => ht.deFinetti)
  obtain ⟨j,hj,hj'⟩ := ((hu.uniform k T δ hδ).and
    (hu.strict.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  refine hx (ρ j) ⟨_,_,hu,A,fun t ht => ?_⟩
  exact hN _ hj' t ht.1 U _ A (hj t ht).le

end Static
end Late
end FengWangKac.Boltzmann

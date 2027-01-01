import FengWangKac.BoltzmannStaticCost

/-! # Entropy comparison with any Fisher hierarchy matching a single block -/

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

theorem kinetic (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ t ≥ 0,
      ∀ (U : ∀ k, ℝ → Configuration k → ℝ) (J : ℝ) (A : Mixture b γ f J U),
        Marginal.variation (block (particles hf.slice hb.folded hγ) k n t) (U k t) ≤ δ →
        entropyAt (particles hf.slice hb.folded hγ) u n t ≤
          K * ((R^m)⁻¹ + R * mixtureGap A u t) + ε := by
  obtain ⟨B,hB,hb₀⟩ := budget
  obtain ⟨C₀,M,hr⟩ := references hl hb m
  let I := √(Fisher.information f)
  let E := 1 + Marginal.moment f
  obtain ⟨K,hK,hc⟩ := cost m B C₀ M I E
  have hz := chain hf.slice hb hν hγ hg hd
  refine ⟨K,hK,fun R hR ε hε => ?_⟩
  obtain ⟨δ,hδ,k,hk,N,hN⟩ := estimate m hB hb₀ C₀ M R I E hR (energy_nn hf) hε
  refine ⟨δ,hδ,k,hk,max (max 2 k) N,?_⟩
  intro n hn t ht U J A hv
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨hn₂,hkn⟩ := max_le_iff.mp h₁
  have hF := LongTime.law hf.slice hb.folded hγ hn₂ ht
  have hh := hN n h₂ _ _ hF.symmetric (CompactChaos.finite hl hf hb.folded hγ hn₂ ht)
    ((version_limit hl).density _ ht) (hr t ht) (hz.full_law hn₂ ht)
    (balanced (version_limit hl) hf hF ht) _ J (A.mix t)
  have hi : Integrable (U k (max 0 t)) := by
    rw [max_eq_right ht]
    exact (A.hier.law k t ht).integrable
  have hv' : Marginal.variation
      (marginalDensity hkn (particles hf.slice hb.folded hγ n t)) (U k (max 0 t)) ≤ δ := by
    simpa only [block,dif_pos hkn,max_eq_right ht] using hv
  have hu := hh hi hkn hv'
  rw [tensor_entropy_congr _ (version_eq hl ht),rep_total _ (version_eq hl ht)] at hu
  exact hu.trans (add_le_add_right (hc R hR _ (total_range (A.mix t) (hl.density _ ht)).1) _)

end Static
end Late
end FengWangKac.Boltzmann

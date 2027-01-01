import FengWangKac.BoltzmannStaticYoung

/-! # Bounding the gap using elapsed time since any weakly chaotic pair law -/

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

def age (γ s t : ℝ) := min 1 ((t-s)^(2/(-2-γ)))

theorem age_mem (γ : ℝ) (ht : s ≤ t) : age γ s t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr ht) _),min_le_left ..⟩

theorem departure (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ ρ₀ U, Marginal.Limit (particles hf.slice hb.folded hγ) ρ₀ U →
      ∀ A : Mixture b γ f (√(Fisher.information f)) U, ∀ s, 0 ≤ s →
      WeakPairConvergence (particles hf.slice hb.folded hγ) u s → ∀ t, s ≤ t → mixtureGap A u t ≤ P * age γ s t := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  have ha : 0 < -2-γ := by linarith [hb.exponent.1]
  obtain ⟨n,hn⟩ := exists_nat_gt (2*SharpTransfer.growth b γ f)
  let B := 2^n * SharpTransfer.error b f * (1+(√(Fisher.information f))^2)
  let P := max 1 B
  have hp : 1 ≤ P := le_max_left ..
  refine ⟨P,hp,fun ρ₀ U hu A s hs hw t ht => ?_⟩
  have h₀ := mixture_zero hl (first_of_power hb hν) hs A
    (weak_factors hl hf hb hν hγ hg hd hs hw ρ₀ U hu)
  have he := (total_range (A.mix t) (hl.density t (hs.trans ht))).2
  rw [age,mul_min_of_nonneg _ _ (zero_le_one.trans hp),mul_one]
  refine le_min (he.trans hp) ?_
  have hd' := sub_nonneg.mpr ht
  have hp' := zero_le_one.trans hp
  rcases ht.eq_or_lt with rfl|hx
  · rw [h₀]
    positivity
  have hh := SharpTransfer.stability hl A ha (by ring) (n := n) (by linarith) hs hx
  rw [h₀,zero_add] at hh
  refine hh.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 B)
    (Real.rpow_nonneg hd' _))
  unfold B
  exact le_of_eq (by ring)

end Static
end Late
end FengWangKac.Boltzmann

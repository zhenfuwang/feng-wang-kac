import FengWangKac.BoltzmannStaticElapsed

/-! # Entropy departure of every order strictly below the inverse-collision exponent -/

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

theorem exponent (hη : 0 < p₁) (hp : p₁ < p₂) :
    ∃ m : ℕ, 0 < m ∧ p₁ ≤ p₂ * fraction m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (p₁/(p₂-p₁))
  have hz := sub_pos.mpr hp
  refine ⟨m,Nat.cast_pos.mp ((div_pos hη hz).trans hm),?_⟩
  rw [fraction,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [(div_lt_iff₀ hz).mp hm]

theorem age_power (hη : 0 < p₁) (hm : 0 < m)
    (hp : p₁ ≤ 2/(-2-γ) * fraction m) (ht : s ≤ t) :
    (age γ s t)^(fraction m) ≤ (t-s)^p₁ := by
  have h₀ := sub_nonneg.mpr ht
  have ha := (age_mem γ ht).1
  have hf := (fraction_pos hm).le
  rcases le_total (t-s) 1 with hh|hh
  · refine (Real.rpow_le_rpow ha (min_le_right ..) hf).trans ?_
    rw [← Real.rpow_mul h₀]
    exact Real.rpow_le_rpow_of_exponent_ge' h₀ hh hη.le hp
  exact (Real.rpow_le_one ha (age_mem γ ht).2 hf).trans (Real.one_le_rpow hh hη.le)

/-- For every exponent below 2/(-2-γ), the same tolerance and particle
threshold work for every weakly chaotic start and every later time. -/
theorem flat_entropy (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2)
    (hη : 0 < p₁) (hp : p₁ < 2/(-2-γ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → entropyAt (particles hf.slice hb.folded hγ) u n t ≤ K * (t-s)^p₁ + ε := by
  obtain ⟨m,hm,he⟩ := exponent hη hp
  obtain ⟨K,hK,h⟩ := optimized hl hf hb hγ hg hd hc hm
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [h ε hε] with n hn s hs hw t ht
  exact (hn s hs hw t ht).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (age_power hη hm he ht) hK.le) _)

end Static
end Late
end FengWangKac.Boltzmann

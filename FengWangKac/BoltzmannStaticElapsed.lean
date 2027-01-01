import FengWangKac.BoltzmannStaticAge

/-! # Uniform entropy control for all pairs of times and any fixed cutoff -/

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

theorem elapsed (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → entropyAt (particles hf.slice hb.folded hγ) u n t ≤
          K * ((R^m)⁻¹ + R * age γ s t) + ε := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  obtain ⟨K,hK,h⟩ := envelope hl hf hb hν hγ hg hd m
  obtain ⟨P,hP,hp⟩ := departure hl hf hb hγ hg hd hc
  have hp' := zero_lt_one.trans_le hP
  refine ⟨K*P,by positivity,fun R hR ε hε => ?_⟩
  have hr := zero_lt_one.trans_le hR
  obtain ⟨T,_,hT⟩ := (Late.joint hl hf hb hγ hg hd hc).entropy ε hε
  filter_upwards [hT,h R hR T ε hε] with n hn he s hs hw t ht
  rcases le_total T t with h₁|h₁
  · have ha := (age_mem γ ht).1
    exact (hn t h₁).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨ρ₀,U,hu,A,hA⟩ := he
  refine (hA t ⟨hs.trans ht,h₁⟩).trans (add_le_add_right ?_ _)
  rw [mul_assoc K P,mul_add P,mul_left_comm P R]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (by positivity) hP)
    (mul_le_mul_of_nonneg_left (hp ρ₀ U hu A s hs hw t ht) hr.le)) hK.le

theorem optimized (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → entropyAt (particles hf.slice hb.folded hγ) u n t ≤
          K * (age γ s t)^(fraction m) + ε := by
  obtain ⟨K,hK,h⟩ := elapsed hl hf hb hγ hg hd hc m
  refine ⟨2*K,by positivity,fun ε hε => ?_⟩
  obtain ⟨A,hA⟩ := finitely_many hm hK (half_pos hε)
  have hz := A.eventually_all.mpr fun R _ => h R R.property _ (half_pos hε)
  filter_upwards [hz] with n hn s hs hw t ht
  obtain ⟨R,hR,hr⟩ := hA _ (age_mem γ ht)
  have he := hn R hR s hs hw t ht
  linarith only [he,hr]

end Static
end Late
end FengWangKac.Boltzmann

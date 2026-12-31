import FengWangKac.BoltzmannRenewalAgreement

/-! # Only singular times without one-sided weak peak control need uniqueness -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Renewal
open EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}
variable {q N x y z ξ₁ : ℝ}
variable {v₃ : ℝ → Velocity → ℝ}
open Continuation.Partial.Smoothing

theorem decay_of_local (hl : S.Limit σ u₀) (hs : 0 ≤ s) (ha : 0 < A)
    (hh : Continuation.Partial.LocallyBounded u₀ s) :
    RightDecayAt A u₀ s := by
  obtain ⟨d,hd,M,hM,h⟩ := hh
  intro ε hε
  have hp := Real.rpow_pos_of_pos hM A
  let δ := min (d/2) (ε/M^A)
  have hδ : 0 < δ := lt_min (half_pos hd) (div_pos hε hp)
  refine ⟨s+δ,lt_add_of_pos_right _ hδ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t-s ≤ δ := by linarith only [ht.2]
  have hr : t ∈ Metric.ball s d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    exact ht'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd))
  filter_upwards [h t hr] with v hv
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    ((hl.density t (hs.trans ht.1.le)).nonneg v) hv ha.le)
      (sub_nonneg.mpr ht.1.le)).trans
    ((le_div_iff₀ hp).mp (ht'.trans (min_le_right _ _)))

theorem critical_peak (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ha : γ < -2) (hr : ν₀ < 2*(γ+3))
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    ∃ s ∈ Continuation.Partial.singular u₀, (¬ WeakPeakAt (-γ-2) u₀ s) ∧
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ r) ∧
      ¬ UniqueAfter b γ (version S σ) s := by
  obtain ⟨s,hs,ho,hp,he⟩ := obstructed hl hf hb hν hγ hg hd hn
  have hu : ¬ WeakPeakAt (-γ-2) u₀ s := by
    intro hw
    obtain ⟨t,ht,hc⟩ := hw.control hl hb hν ha hr hs.le
    exact ho t ht hc
  have hA : 0 < -γ-2 := by linarith
  exact ⟨s,⟨hs,fun h => hu ((decay_of_local hl hs.le hA h).weak hl hA hs.le)⟩,hu,hp,he⟩

theorem chaos_off_control (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ha : γ < -2) (hr : ν₀ < 2*(γ+3))
    (he : ∀ s ∈ Continuation.Partial.singular u₀, (¬ WeakPeakAt (-γ-2) u₀ s) →
      UniqueAfter b γ (version S σ) s) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ := by
  by_contra hn
  obtain ⟨s,hs,hp,_,hn'⟩ := critical_peak hl hf hb hν hγ hg hd ha hr hn
  exact hn' (he s hs hp)

end Renewal
end FengWangKac.Boltzmann

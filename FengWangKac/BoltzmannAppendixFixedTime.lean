import FengWangKac.BoltzmannAppendixFixedGrowth
import FengWangKac.BoltzmannAppendixReadyOrbit

/-! # Choosing time instead of shrinking the prescribed Gaussian exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

variable {b₀ : Angular}

theorem fixed_time (b : Angular) (γ s : ℝ) (hm : 0 < M) (ht : 0 < T) :
    ∃ t ∈ Ioc (0:ℝ) T, ∀ r ≤ t, exp (fixedGrowth b γ s (2*M)*r) * M < 2*M := by
  let d := fixedGrowth b γ s (2*M)
  have hd : 0 < d := fixedGrowth_pos _ _ _ _
  have hc : Continuous (fun r : ℝ => exp (d*r) * M) := by fun_prop
  have h₀ : exp (d*0) * M < 2*M := by rw [mul_zero,exp_zero,one_mul]; linarith
  have hex : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 T ∧ exp (d*t) * M < 2*M := by
    filter_upwards [Ioc_mem_nhdsGT ht,
      mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds h₀))]
      with t ht' hp
    exact ⟨ht',hp⟩
  obtain ⟨t,ht',hp⟩ := hex.exists
  exact ⟨t,ht',fun r hr => (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hr hd.le)) hm.le).trans_lt hp⟩

theorem Orbit.fixed_budget (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hm : 0 < M) (hi : Ready s M (u 0))
    (ht : ∀ r ≤ T, exp (fixedGrowth b₀ γ s (2*M)*r)*M < 2*M) :
    Budget s u T (2*M) := by
  have hM : M < 2*M := by linarith
  obtain ⟨D,hD,hf⟩ := h.uniform_tail
  refine simultaneous (u := fun t => profile s (u t)) (hm.trans hM) h.profile_joint
    h.mass_continuous (fun v => (hi.1 v).trans_lt hM) (hi.2.1.trans_lt hM) hD hf ?_
  intro r hr he
  exact (h.restrict (Ioc_subset_Icc_self hr)).fixed_step hb hdom he hm.le hi.1 hi.2.1 (ht _ hr.2)

theorem Ready.fixed_orbit (h : Ready s M f) (hb : b.Cutoff) (hfold : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hγ : VerySoft γ) (hf : PositiveDensity f)
    (hs : 0 < s) (hg : Guard 2 (profile s f) L 1 1) (hm : 0 < M) (hT : 0 < T)
    (ht : ∀ r ≤ T, exp (fixedGrowth b₀ γ s (2*M)*r)*M < 2*M) :
    ∃ u, u 0 = f ∧ Orbit b γ u T s ∧ Budget s u T (2*M) := by
  obtain ⟨u,τ,hτ,hu,ho,he⟩ := h.orbit_until hb hγ hf hs hg (by linarith : M ≤ 2*M) hT
  have hw := ho.fixed_budget hfold hdom hm (hu.symm ▸ h) (fun r hr => ht r (hr.trans hτ.2))
  have heq : τ = T := by
    refine hτ.2.eq_of_not_lt fun hlt => ?_
    obtain ⟨v,hv⟩ := he hlt
    exact ((hw τ (right_mem_Icc.mpr ho.time)).1 v).not_gt hv
  subst τ
  exact ⟨u,hu,ho,hw⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann

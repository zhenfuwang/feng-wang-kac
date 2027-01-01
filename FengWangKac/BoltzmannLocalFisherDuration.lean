import FengWangKac.BoltzmannLocalFisherMixedGlobal

/-! # A single Fisher threshold with a lower bound on occupation time if uniform chaos fails -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open Sharp.Sobolev Comparison.GradientChaos
variable {G₃ : Velocity → Velocity}

theorem duration (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ H > (0:ℝ), ∃ δ > (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ),
        δ*r^(-γ-2) < Fisher.information f *
          volume.real (physical u T H ν₀ r (δ/H*r^(-γ-ν₀-2))) := by
  obtain ⟨T,hT,hp,hh⟩ := physical_failure hl hf hb hg hd hc hn
  refine ⟨T,hT,hp,fun H hH => ?_⟩
  obtain ⟨δ,hδ,h⟩ := hh H hH
  refine ⟨δ,hδ,?_⟩
  apply ((h.and_eventually (small_cost hb.exponent.1 hT H)).and_eventually
    self_mem_nhdsWithin).mono
  rintro r ⟨⟨⟨X,hX,hx⟩,he⟩,hr⟩
  have hr' : 0 < r := hr
  have hm := measureReal_mono (μ := volume)
    (show physical u T H ν₀ r X ⊆ Ioo (T-H*r^ν₀) T from fun _ h' => h'.1) measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hm
  have hy : δ/H*r^(-γ-ν₀-2) ≤ X := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < H*r^ν₀)
    refine le_trans (le_of_eq ?_) (hx.le.trans (mul_le_mul_of_nonneg_left hm hX.le))
    rw [show -γ-2 = -γ-ν₀-2+ν₀ by ring,Real.rpow_add hr']
    field_simp
  have hne : (physical u T H ν₀ r X).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro hz
    rw [hz,measureReal_empty,mul_zero] at hx
    exact (not_lt_of_ge (by positivity)) hx)
  obtain ⟨t,ht,x,hx'⟩ := hne
  have ht' := (sub_nonneg.mpr he).trans ht.1.le
  have hi := hx'.le.trans ((setIntegral_le_integral (field_int (hl.canonical_slice ht'))
    (ae_of_all _ fun _ => sq_nonneg _)).trans (hl.fisher_solution.information ht'))
  refine hx.trans_le (mul_le_mul hi (measureReal_mono ?_
    (measure_ne_top_of_subset (s := Ioo (T-H*r^ν₀) T) ?_ measure_Ioo_lt_top.ne))
    measureReal_nonneg (hX.le.trans hi))
  · rintro t ⟨h₁,x,h₂⟩
    exact ⟨h₁,x,hy.trans_lt h₂⟩
  exact fun _ h' => h'.1

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

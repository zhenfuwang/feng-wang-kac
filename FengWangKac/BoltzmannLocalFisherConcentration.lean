import FengWangKac.BoltzmannLocalFisherGlobal

/-! # Fisher concentration on arbitrarily small balls before any singularity -/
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

def Concentrates (S : Scheme b γ f) (φ : ℕ → ℕ) (T κ : ℝ) :=
  ∀ s ∈ Ico (0:ℝ) T, ∀ R₀ > (0:ℝ), ∀ X ≥ (0:ℝ),
    ∃ᶠ t in ae (volume.restrict (Ioo s T)), ∃ R ∈ Ioo (0:ℝ) R₀, ∃ x : Velocity, ∀ᶠ n in atTop,
      X*R^(κ-2) < ∫ v in closedBall x R, energyDensity (amplitude (S.path (φ n) t)) v

theorem concentration (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (h : ¬ Partial.LocallyBounded u T) :
    Concentrates S φ T (-γ-ν₀) := by
  intro s hs R₀ hR₀ X hX
  by_contra hh
  rw [not_frequently,Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hh
  let a := -γ-ν₀-2
  have ha : 0 ≤ a := by unfold a; linarith
  let Y := max X (Fisher.information f/4/R₀^a)
  have hy : 0 ≤ Y := hX.trans (le_max_left _ _)
  apply h
  refine (budget_iff hl hb hc ht).mp ⟨s,hs,Y,hy,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with t h₀ ht'
  intro R hR x
  rcases lt_or_ge R R₀ with hr|hr
  · by_contra hn
    refine h₀ ⟨R,⟨hR,hr⟩,x,(not_frequently.mp hn).mono fun n hn' => ?_⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (lt_of_not_ge hn')
  apply Eventually.frequently
  filter_upwards with n
  have hp := hs.1.trans ht'.1.le
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) hp
  have hi := S.information (φ n) hp
  unfold Fisher.information at hi
  refine (setIntegral_le_integral (amplitude_energy_int hf)
    (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
  refine le_trans (b := Fisher.information f/4) (by unfold Fisher.information; linarith) ?_
  have he := (div_le_iff₀ (by positivity : 0 < R₀^a)).mp (show Fisher.information f/4/R₀^a ≤ Y
    from le_max_right _ _)
  exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀.le hr ha) hy)

theorem failure (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      Concentrates S φ T (-γ-ν₀) := by
  obtain ⟨T,hT,hs,_,hp,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  exact ⟨T,hT,hp,concentration hl hb hc hT ((LeftPeak.type_iff hl hb hc hT).mp hs)⟩

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

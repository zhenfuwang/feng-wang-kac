import FengWangKac.BoltzmannFocusMaximum

/-! # The derivative of the maximum with an independent localization radius -/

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

open CapMass

theorem maximum_change (hf : Density f) (hg : Density g) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    maximum n a r y f - maximum n a r y g ≤ velocityL1 f g := by
  obtain ⟨x,hx⟩ := peak_exists hf ha hr hn y
  rw [hx.eq]
  refine (sub_le_sub_left (below hg ha hr hn x y) _).trans ?_
  rw [focused,focused,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (shade_pos ha _ _ _).le]
  exact (mul_le_of_le_one_left (abs_nonneg _) (shade_le ha _ _ _)).trans
    ((probe_cap hr).sample_dist hf hg x)

def evolution (n : ℕ) (a r : ℝ) (y : Velocity) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  maximum n a r y (u t)

theorem evolution_lip (hl : S.Limit φ u) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ (evolution n a r y u) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,abs_le']
  change _ ≤ S.modulus * _ ∧ _ ≤ S.modulus * _
  refine ⟨(maximum_change (hl.density s hs) (hl.density t ht) ha hr hn y).trans
    (hl.lipschitz hs ht),?_⟩
  rw [neg_sub,abs_sub_comm]
  exact (maximum_change (hl.density t ht) (hl.density s hs) ha hr hn y).trans
    (hl.lipschitz ht hs)

theorem evolution_deriv (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (ht : 0 < t)
    (hx : Peak n a r y (u t) x) (hd : DifferentiableAt ℝ (evolution n a r y u) t) :
    deriv (evolution n a r y u) t = shade n a y x * CapMass.motion b γ (u t) x r := by
  have hm : IsLocalMin (fun t => evolution n a r y u t - focused n a r y (u t) x) t := by
    filter_upwards [Ici_mem_nhds ht] with z hz
    dsimp only [evolution]
    rw [hx.eq,sub_self]
    exact sub_nonneg.mpr (below (hl.density _ hz) ha hr hn x y)
  rw [← flux_test (CapMass.test_int hl hb hν ht.le hr x) (hl.difference_integrable ht.le) hr]
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    (hd.hasDerivAt.sub ((sample_deriv hl ht (probe_cap hr) x).const_mul _)))

theorem evolution_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ x, Peak n a r y (u t) x ∧
      deriv (evolution n a r y u) t = shade n a y x * CapMass.motion b γ (u t) x r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (evolution_lip hl ha hr hn y).ae_differentiableWithinAt_of_mem_real]
    with t ht hd
  have ht' := mem_Ioi.mp ht
  have hh := (hd (mem_Ici.mpr ht'.le)).differentiableAt (Ici_mem_nhds ht')
  obtain ⟨x,hx⟩ := peak_exists (hl.density _ ht'.le) ha hr hn y
  exact ⟨x,hx,evolution_deriv hl hb hν ha hr hn ht' hx hh⟩

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

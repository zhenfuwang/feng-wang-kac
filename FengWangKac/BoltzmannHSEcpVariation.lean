import FengWangKac.BoltzmannHSEcpShadow
import FengWangKac.BoltzmannCapMassBarrier

/-! # Absolute continuity and variation of the localized maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
theorem shadow_change (hf : Density f) (hg : Density g) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    shadow n r y f - shadow n r y g ≤ velocityL1 f g := by
  obtain ⟨x,hx⟩ := attained hf hr hn y
  rw [hx.eq]
  refine (sub_le_sub_left (focus_bound hg hr hn x y) _).trans ?_
  rw [focus,focus,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (shade_pos hr _ _ _).le]
  exact (mul_le_of_le_one_left (abs_nonneg _) (shade_le hr _ _ _)).trans
    ((probe_cap hr).sample_dist hf hg x)

def track (n : ℕ) (r : ℝ) (y : Velocity) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  shadow n r y (u t)

theorem track_lip (hl : S.Limit φ u) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ (track n r y u) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,abs_le']
  change _ ≤ S.modulus * _ ∧ _ ≤ S.modulus * _
  refine ⟨(shadow_change (hl.density s hs) (hl.density t ht) hr hn y).trans
    (hl.lipschitz hs ht),?_⟩
  rw [neg_sub,abs_sub_comm]
  exact (shadow_change (hl.density t ht) (hl.density s hs) hr hn y).trans
    (hl.lipschitz ht hs)

theorem track_deriv (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : 0 < r) (hn : 1 ≤ n) (ht : 0 < t)
    (hx : LocalPeak n r y (u t) x) (hd : DifferentiableAt ℝ (track n r y u) t) :
    deriv (track n r y u) t = shade n r y x * CapMass.motion b γ (u t) x r := by
  have hm : IsLocalMin (fun a => track n r y u a - focus n r y (u a) x) t := by
    filter_upwards [Ici_mem_nhds ht] with a ha
    dsimp only [track]
    rw [hx.eq,sub_self]
    exact sub_nonneg.mpr (focus_bound (hl.density _ ha) hr hn x y)
  rw [← flux_test (CapMass.test_int hl hb hν ht.le hr x) (hl.difference_integrable ht.le) hr]
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    (hd.hasDerivAt.sub ((sample_deriv hl ht (probe_cap hr) x).const_mul _)))

theorem track_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ x, LocalPeak n r y (u t) x ∧
      deriv (track n r y u) t = shade n r y x * CapMass.motion b γ (u t) x r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (track_lip hl hr hn y).ae_differentiableWithinAt_of_mem_real]
    with t ht hd
  have ht' := mem_Ioi.mp ht
  have hh := (hd (mem_Ici.mpr ht'.le)).differentiableAt (Ici_mem_nhds ht')
  obtain ⟨x,hx⟩ := attained (hl.density _ ht'.le) hr hn y
  exact ⟨x,hx,track_deriv hl hb hν hr hn ht' hx hh⟩

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

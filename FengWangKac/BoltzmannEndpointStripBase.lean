import FengWangKac.BoltzmannHSEcjClassical
import FengWangKac.BoltzmannWeightedEndpointClosed

/-! # Uniform interior estimates on bounded strips at the second line -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace EndpointStrip
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Partial Partial.Smoothing
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}

def Strip (u : ℝ → Velocity → ℝ) (t τ : ℝ) : Prop :=
  0 ≤ t ∧ ∃ M > (0:ℝ), ∀ a ∈ Icc t τ, ∀ᵐ v ∂volume, u a v ≤ M

theorem Strip.growth (h : Strip u t τ) (hl : S.Limit φ u) (hα : α ∈ Ioo (0:ℝ) 3) (X : ℝ) :
    ∃ K, UniformGrowth u X α K t τ := by
  obtain ⟨ht,M,hM,hm⟩ := h
  let C := π*4/3*M
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1+C,?_⟩
  intro a ha x _ r hr _
  have hf := hl.density _ (ht.trans ha.1)
  rcases le_total r 1 with hh|hh
  · have he : LocalBound (u a) (‖x‖+r) M := (hm a ha).mono fun _ h _ => h
    refine (he.ball hf le_rfl hr).trans ?_
    rw [show π*4/3*r^3*M = C*r^(3:ℝ) by unfold C; norm_num; ring]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_le_rpow_of_exponent_ge hr hh hα.2.le) (by positivity) (by positivity)
  refine (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans ?_
  rw [hf.mass]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hc)
    (Real.one_le_rpow hh hα.1.le)

theorem base (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (h : Strip u t τ) (hs : t < s) (hτ : s ≤ τ) (hX : 0 ≤ X) :
    ∃ M ≥ (1:ℝ), Parabolic u X (ν₀^2/4000000) M s τ := by
  let Δ := layout hb.exponent.1 hu
  have ha := (orders_fit hb.exponent.1 hu Δ).1
  have hx : 1 ≤ X+2+1 := by linarith
  obtain ⟨T,hT,⟨H₀⟩⟩ := future_setup hl hb hu hγ hx (h.1.trans (hs.le.trans hτ))
  obtain ⟨M,hm⟩ := h.growth hl (show Δ.α ∈ Ioo (0:ℝ) 3 from
    ⟨by linarith [hb.exponent.1],Δ.gain.2⟩) (X+2+1+1)
  let H₁ : Patch u ν₀ (X+2+1) Δ.α t τ :=
    ⟨T,H₀,max M H₀.B,le_max_right _ _,h.1,hT.le,ha,Δ.gain.2,hm.enlarge (le_max_left _ _)⟩
  obtain ⟨C,hC,R,hR,hf⟩ := flat_uniform Δ H₁ hs
  have hd : Δ.δ/4 = ν₀^2/4000000 := by
    change ν₀^2/10^6/4 = _
    ring
  rw [← hd]
  exact parabolic hl (h.1.trans hs.le) hC.le hR (div_pos Δ.positive (by norm_num)) hf

end EndpointStrip
end FengWangKac.Boltzmann.Continuation.Viscosity

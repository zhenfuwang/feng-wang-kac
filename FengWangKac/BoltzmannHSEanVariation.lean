import FengWangKac.BoltzmannHSEanCharge

/-! # The contact inequality with an explicit negative jump reserve -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem distant_reaction (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Regular f ν₀ X B P) (hp : Probe r ψ) (hc : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 ≤ κ₀) (hF : Floor f X κ₀) (hx : Top X ψ f x) :
    r^ν₀ * (∫ w in (closedBall x (L*r))ᶜ,
      f w * reaction b γ X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w) ≤
      farCost ν₀ B G L A r * P * Z + source G B * r^(3+ν₀)*P := by
  have hi := (reaction_int hb hγ hf.toSlice hp x).sub
    ((reserve_int hb hp hf.basic hs.radius X x).const_mul κ₀)
  have hj := charge_expected hb hγ hf.toSlice hs hx.inside hc.positive
  rw [← integral_const_mul]
  refine (integral_mono_ae (hi.integrableOn.const_mul _)
    hj.integrable.integrableOn ?_).trans
    ((setIntegral_le_integral hj.integrable (ae_of_all _ (charge_nn hb hf.toSlice hs
      hc.positive γ x))).trans hj.le)
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
    ae_restrict_of_ae hF] with w hw h₀
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm] at hw
  exact far_price hb hf hp hc hx hγ hs (le_of_not_ge hw) hκ h₀

def influence (ν₀ B G L A η r : ℝ) :=
  near_cost L G * η^(1-ν₀)*B + farCost ν₀ B G L A r

def localizedCost (γ ν₀ G L η : ℝ) :=
  near_cost L G * η^(γ+1) * L^(2+ν₀)

def price (γ ν₀ X B G L A η r P : ℝ) (f : Velocity → ℝ) :=
  influence ν₀ B G L A η r * P +
    localizedCost γ ν₀ G L η * envelope X (2+ν₀) (L*r) f

def variation (b : Angular) (γ X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) :=
  gate X x * (∫ v, ψ (v-x) * flux b γ f v)

theorem contact_reserve (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Regular f ν₀ X B P) (hp : Probe r ψ) (hc : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 ≤ κ₀) (hF : Floor f X κ₀)
    (hx : Top X ψ f x) (hη : 0 < η)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * (variation b γ X ψ f x - κ₀ * ∫ w, reserve b (K*r) X ψ f x w) ≤
      price γ ν₀ X B G L A η r P f * Z + source G B * r^(3+ν₀)*P := by
  let F := fun w => f w * reaction b γ X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w
  have hi₁ := reaction_int hb hγ hf.toSlice hp x
  have hi₂ := (reserve_int hb hp hf.basic hs.radius X x).const_mul κ₀
  have hj : Integrable F := hi₁.sub hi₂
  have h₁ := near_reaction hb hγ hf.toSlice hp hc hη hs.long hx.inside hs.small hs.unit
  have h₂ := distant_reaction hb hγ hf hp hc hs hκ hF hx
  have hh : (∫ w in closedBall x (L*r), F w) =
      ∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    unfold F
    rw [reserve_zero hs hw,mul_zero,sub_zero]
  rw [variation,reaction_formula hb hγ hf.toSlice hp x hi,← integral_const_mul,
    ← integral_sub hi₁ hi₂]
  change r^ν₀ * (∫ w, F w) ≤ _
  rw [← integral_add_compl (measurableSet_closedBall (x := x) (ε := L*r)) hj,hh,mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by unfold price localizedCost influence nearby; ring)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

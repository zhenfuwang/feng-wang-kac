import FengWangKac.BoltzmannHSEajPortion

/-! # Disintegrating the collision operator with frozen displacements -/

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

def still (b : Angular) (γ s : ℝ) (ψ : Velocity → ℝ) (x w v : Velocity) (σ : Direction) :=
  brief b (incoming (x,w)) s σ * frozen γ ψ x w v σ

def fixedRate (b : Angular) (γ s X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  gate X x * (∫ v, f v * (∫ σ, still b γ s ψ x w v σ ∂surface))

theorem still_meas (hp : Probe r ψ) (b : Angular) (γ s : ℝ) (x w : Velocity) :
    Measurable (Function.uncurry (still b γ s ψ x w)) := by
  have hσ : Continuous (fun σ => shift (x,w) σ) := by unfold shift; fun_prop
  have hh : Continuous (fun p : Velocity × Direction =>
      kick ψ x p.1 (shift (x,w) p.2)) :=
    (hp.cont.comp ((continuous_fst.add (hσ.comp continuous_snd)).sub continuous_const)).sub
      (hp.cont.comp (continuous_fst.sub continuous_const))
  exact ((brief_meas b (incoming (x,w)) s).comp measurable_snd).mul
    (measurable_const.mul hh.measurable)

theorem still_expected (hb : Charges b ν₀ G) (hp : Probe r ψ) (hs : 0 < s)
    (γ : ℝ) (x w v : Velocity) :
    Expected surface (fun σ => |still b γ s ψ x w v σ|)
      ((‖x-w‖^γ*‖x-w‖/r) * (G*s^(1-ν₀))) := by
  have hr := hp.radius
  have hm : Measurable (still b γ s ψ x w v) := by
    have hh := (still_meas hp b γ s x w).comp
      (show Measurable (fun σ : Direction => (v,σ)) from measurable_const.prodMk measurable_id)
    simp only [Function.comp_def,Function.uncurry] at hh
    exact hh
  refine ((hb.short (incoming (x,w)) hs).scale
    (show 0 ≤ ‖x-w‖^γ*‖x-w‖/r by positivity)).mono hm.abs (fun _ => abs_nonneg _) ?_
  intro σ
  rw [still,abs_mul,abs_of_nonneg (brief_nn _ _ _ _)]
  exact (mul_le_mul_of_nonneg_left (frozen_le hp γ x w v σ) (brief_nn _ _ _ _)).trans_eq
    (by ring)

theorem still_int (hb : Charges b ν₀ G) (hp : Probe r ψ) (hs : 0 < s)
    (γ : ℝ) (x w v : Velocity) :
    Integrable (still b γ s ψ x w v) surface := by
  refine from_abs ?_ (still_expected hb hp hs γ x w v).integrable
  have hh := (still_meas hp b γ s x w).comp
    (show Measurable (fun σ : Direction => (v,σ)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def,Function.uncurry] at hh
  exact hh

theorem still_joint (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f) (hs : 0 < s)
    (γ : ℝ) (x w : Velocity) :
    Integrable (fun p : Velocity × Direction => f p.1 * still b γ s ψ x w p.1 p.2)
      (volume.prod surface) := by
  have hm : Measurable (fun p : Velocity × Direction =>
      f p.1 * still b γ s ψ x w p.1 p.2) :=
    (hf.measurable.comp measurable_fst).mul (still_meas hp b γ s x w)
  refine from_abs hm ?_
  have hk := (show Expected volume f 1 from ⟨hf.integrable,hf.mass.le⟩).scale
    (show 0 ≤ (‖x-w‖^γ*‖x-w‖/r) * (G*s^(1-ν₀)) by
      have := hb.size
      have := hp.radius
      positivity)
  apply (Fisher.Temporal.joint hm.abs (fun _ => abs_nonneg _) hk ?_).integrable
  filter_upwards with v
  have hi := (still_expected hb hp hs γ x w v).scale (hf.nonneg v)
  simp only [abs_mul,abs_of_nonneg (hf.nonneg _)]
  exact hi.trans (mul_comm _ _).le

theorem fixed_int (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f) (hs : 0 < s)
    (γ : ℝ) (x w : Velocity) :
    Integrable (fun v => f v * (∫ σ, still b γ s ψ x w v σ ∂surface)) := by
  have hi := (still_joint hb hp hf hs γ x w).integral_prod_left
  simpa only [integral_const_mul] using hi

theorem kick_integral (hp : Probe r ψ) (hf : Density f) (x z : Velocity) :
    (∫ v, f v * kick ψ x v z) = sample ψ f (x-z)-sample ψ f x := by
  rw [sample,sample,← integral_sub (hp.int hf (x-z)) (hp.int hf x)]
  apply integral_congr_ae
  filter_upwards with v
  rw [kick,show v+z-x = v-(x-z) by abel]
  ring

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

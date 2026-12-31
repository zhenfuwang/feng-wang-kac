import FengWangKac.BoltzmannHSEchSquareRoot

/-! # Absolute convergence and the unweighted frame formula for the literal collision integral -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
def fixed (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  ∫ J, exchange γ g v s J ∂spinLaw 0

def effort (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) (p : Impact) :=
  speed (v,p.1)^γ * impactChange g v p

theorem effort_meas (hg : Measurable g) (γ : ℝ) (v : Velocity) :
    Measurable (effort γ g v) := by
  have hp : Measurable (product g g) := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hm : Measurable (impactChange g v) :=
    (hp.comp (continuous_outgoing.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable).sub
        (hp.comp (measurable_const.prodMk measurable_fst))
  exact ((measurable_const.sub measurable_fst).norm.pow_const _).mul hm

theorem effort_rate (b : Angular) (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) (p : Impact) :
    partnerRate b 0 v p * effort γ g v p =
    partnerRate b γ v p * impactChange g v p := by
  rw [partnerRate,partnerRate,effort]
  by_cases h : speed (v,p.1) = 0
  · simp [full,isotropic,h]
  rw [full_eq h,full_eq h,Real.rpow_zero]
  ring

theorem effort_map (b : Angular) (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) :
    (fun z => effort γ g v (impactMap v z)) =ᵐ[(spinLaw 0).prod (angleMeasure b)]
      fun z => exchange γ g v z.2 z.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos 0)] with z hz
  rw [effort,impactMap,impactChange,draw_outgoing v z.2 hz,draw_partner]
  have hh : speed (v,partner v z.1) = z.1.1 := by
    rw [speed,relative,norm_sub_rev,partner_dist,abs_of_pos hz]
  rw [hh]
  rfl

theorem root_int (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1/2) :
    Integrable (fun s => √s) (angleMeasure b) := by
  refine (hb.moment hu).congr ?_
  filter_upwards with s
  rw [Real.sqrt_eq_rpow]

theorem joint (hg : Patch g X M) (hx : ‖v‖ ≤ X)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1/2) :
    Integrable (Function.uncurry (exchange γ g v)) ((angleMeasure b).prod (spinLaw 0)) := by
  have hm := exchange_meas hg.measurable v γ
  have hi := (root_int hb hu).const_mul (fee γ M)
  have he := Fisher.Temporal.joint (P := fun z => |Function.uncurry (exchange γ g v) z|)
    hm.abs (fun _ => abs_nonneg _) ⟨hi,le_rfl⟩
    ((angleMeasure_range hb.folded).mono fun _ hs => absolute hg hx hγ hs)
  exact he.integrable.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

def Absolute (b : Angular) (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) :=
  Integrable (fun p => partnerRate b γ v p * impactChange g v p) (volume.prod surface)

theorem frame (hg : Patch g X M) (hx : ‖v‖ ≤ X)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1/2) :
    Absolute b γ g v ∧ Integrable (fixed γ g v) (angleMeasure b) ∧
      Boltzmann.Q (full b γ) g g v = ∫ s, fixed γ g v s ∂angleMeasure b := by
  have hi := joint hg hx hγ hb hu
  have hm := effort_meas hg.measurable γ v
  have hj := (impact_integrable b 0 v hm).mp
    (hi.swap.congr (effort_map b γ g v).symm)
  have he := (integral_congr_ae (effort_map b γ g v)).symm.trans (impact_integral b 0 v hm)
  simp_rw [effort_rate] at hj he
  refine ⟨hj,hi.integral_prod_left,?_⟩
  rw [integral_prod _ hj] at he
  rw [Q_eq]
  exact he.symm.trans (integral_prod_symm _ hi.swap)

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

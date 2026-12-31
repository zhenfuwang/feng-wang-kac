import FengWangKac.BoltzmannHSEaiError

/-! # Splitting the unsymmetrized angular generator -/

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

def portion (k : Pair → Direction → ℝ) (γ : ℝ) (ψ : Velocity → ℝ) (x : Velocity)
    (p : Pair) := ∫ σ, k p σ * swing γ ψ x p σ ∂surface

def minor (b : Angular) (s : ℝ) (p : Pair) := brief b (incoming p) s

def major (b : Angular) (s : ℝ) (p : Pair) := wide b (incoming p) s

structure Part (k : Pair → Direction → ℝ) (b : Angular) : Prop where
  meas : Measurable (Function.uncurry k)
  mem : ∀ p σ, k p σ ∈ Icc 0 (b (dot (incoming p) σ))

theorem minor_part (b : Angular) (s : ℝ) : Part (minor b s) b :=
  ⟨Measurable.ite (measurableSet_le (measurable_arccos.comp measurable_cosine) measurable_const)
    (b.measurable.comp measurable_cosine) measurable_const,fun _ _ =>
    ⟨brief_nn _ _ _ _,brief_le _ _ _ _⟩⟩

theorem major_part (b : Angular) (s : ℝ) : Part (major b s) b :=
  ⟨Measurable.ite (measurableSet_lt measurable_const (measurable_arccos.comp measurable_cosine))
    (b.measurable.comp measurable_cosine) measurable_const,fun _ _ =>
    ⟨wide_nn _ _ _ _,wide_le _ _ _ _⟩⟩

namespace Part
variable {κ : Pair → Direction → ℝ} (hk : Part κ b)
include hk

theorem measurable (hp : Probe r ψ) (γ : ℝ) (x : Velocity) :
    Measurable (portion κ γ ψ x) :=
  (hk.meas.mul (swing_meas γ hp x)).stronglyMeasurable.integral_prod_right'.measurable

theorem density_meas (hp : Probe r ψ) (γ : ℝ) (x : Velocity) (p : Pair) :
    Measurable (fun σ => κ p σ * swing γ ψ x p σ) := by
  have hm := (hk.meas.mul (swing_meas γ hp x)).comp
    (show Measurable (fun σ : Direction => (p,σ)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def,Function.uncurry] at hm
  exact hm

theorem expected (hb : Charges b ν₀ G) (hp : Probe r ψ) (γ : ℝ) (x : Velocity) (p : Pair) :
    Expected surface (fun σ => |κ p σ * swing γ ψ x p σ|) (fee γ p/r * G) := by
  refine (hb.action_expected hp γ x p).mono (hk.density_meas hp γ x p).abs
    (fun _ => abs_nonneg _) ?_
  intro σ
  rw [action,abs_mul,abs_mul,abs_of_nonneg (hk.mem p σ).1,abs_of_nonneg (b.nonneg _)]
  exact mul_le_mul_of_nonneg_right (hk.mem p σ).2 (abs_nonneg _)

theorem int (hb : Charges b ν₀ G) (hp : Probe r ψ) (γ : ℝ) (x : Velocity) (p : Pair) :
    Integrable (fun σ => κ p σ * swing γ ψ x p σ) surface :=
  from_abs (hk.density_meas hp γ x p) (hk.expected hb hp γ x p).integrable

theorem along (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x w : Velocity) :
    Integrable (fun v => f v * portion κ γ ψ x (v,w)) := by
  have hm : Measurable (fun v => portion κ γ ψ x (v,w)) :=
    (hk.measurable hp γ x).comp (measurable_id.prodMk measurable_const)
  have hi := (hf.fee_expected hγ w).integrable.const_mul (G/r)
  refine hi.mono' (hf.basic.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.basic.nonneg _)]
  have ha : |portion κ γ ψ x (v,w)| ≤ fee γ (v,w)/r*G :=
    abs_integral_le_integral_abs.trans (hk.expected hb hp γ x (v,w)).le
  refine (mul_le_mul_of_nonneg_left ha (hf.basic.nonneg v)).trans_eq ?_
  rw [show fee γ (w,v) = fee γ (v,w) from congrArg (· ^ (γ+1)) (norm_sub_rev w v)]
  ring

end Part

theorem split_effect (hb : Charges b ν₀ G) (hp : Probe r ψ) (γ s : ℝ)
    (x : Velocity) (p : Pair) :
    effect b γ ψ x p =
      portion (minor b s) γ ψ x p + portion (major b s) γ ψ x p := by
  rw [effect,portion,portion,← integral_add ((minor_part b s).int hb hp γ x p)
    ((major_part b s).int hb hp γ x p)]
  exact integral_congr_ae (ae_of_all _ fun σ => by
    rw [action,split_angle _ _ s σ,add_mul]; rfl)

def partialRate (k : Pair → Direction → ℝ) (γ X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  gate X x * (∫ v, f v * portion k γ ψ x (v,w))

theorem split_reaction (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (s : ℝ) (x w : Velocity) :
    reaction b γ X ψ f x w =
      partialRate (minor b s) γ X ψ f x w + partialRate (major b s) γ X ψ f x w := by
  simp only [reaction,partialRate,fun p => split_effect hb hp γ s x p,mul_add]
  rw [integral_add ((minor_part b s).along hb hγ hf hp x w)
    ((major_part b s).along hb hγ hf hp x w),mul_add]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

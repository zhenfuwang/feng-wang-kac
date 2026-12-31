import FengWangKac.BoltzmannHSLPacket
import FengWangKac.BoltzmannHSEStrip
import FengWangKac.BoltzmannCollisionCongr

/-! # Lower comparison with the hard-sphere collision integral -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

theorem gain_scale (f g : Velocity → ℝ) (c d : ℝ) (v : Velocity) :
    gain (fun x => c*f x) (fun y => d*g y) v = c*d*gain f g v := by
  rw [gain,gain,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [row,row,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [product]
  ring

theorem row_comparison (hf : Piece f R) (hg : Piece g R) (hh : HSE.Band ψ C a)
    (q : Pair) (hp : ∀ᵐ σ ∂surface,
      product f g (outgoing q σ) ≤ product ψ ψ (outgoing q σ)) :
    row f g q ≤ sphereRate.pair.generator (product ψ ψ) q + speed q * product ψ ψ q := by
  have hi := hh.angle q
  have hj := (hard_integrable hardSphere_cutoff zero_lt_one q).mul_const (product ψ ψ q)
  have he : speed q = ∫ σ, sphereRate (q,σ) ∂surface := by
    change _ = (full hardSphere 1).pair.frequency q
    rw [hard_frequency _ zero_lt_one,hardSphere_mass,Real.rpow_one,mul_one]
  rw [he,← integral_mul_const,Jump.generator,← integral_add hi hj]
  refine integral_mono_ae (angle_int hf hg q) (hi.add'' hj) ?_
  filter_upwards [hp] with σ hσ
  refine (mul_le_mul_of_nonneg_left hσ (sphereRate.nonneg (q,σ))).trans_eq ?_
  simp only [Jump.move,Rate.pair_target,after]
  change _ = sphereRate (q,σ) * (product ψ ψ (outgoing q σ) - product ψ ψ q) +
    sphereRate (q,σ) * product ψ ψ q
  ring

theorem gain_comparison_band (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R)
    (hh : HSE.Band ψ C a) (hk : KineticBound ψ E) (hf' : f ≤ᵐ[volume] ψ)
    (hg' : g ≤ᵐ[volume] ψ) :
    ∀ᵐ v : Velocity, gain f g v ≤ Q sphereRate ψ ψ v + (‖v‖ + √E) * ψ v := by
  have hp : ∀ᵐ q : Pair, product f g q ≤ product ψ ψ q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf',
      Measure.quasiMeasurePreserving_snd.ae hg'] with q ha hb
    exact mul_le_mul ha hb (hg.nonneg _) (hh.nonneg _)
  have hb : ∀ᵐ e ∂events, product f g e.1 ≤ product ψ ψ e.1 :=
    Measure.quasiMeasurePreserving_fst.ae hp
  have ht := reversal_preserving.quasiMeasurePreserving.ae hb
  have hn : ∀ᵐ q : Pair, row f g q ≤ sphereRate.pair.generator (product ψ ψ) q +
      speed q * product ψ ψ q := by
    filter_upwards [Measure.ae_ae_of_ae_prod ht] with q hq
    refine row_comparison hf hg hh q ?_
    filter_upwards [hq] with σ hσ
    change product f g (reverse (q,σ)).1 ≤ product ψ ψ (reverse (q,σ)).1 at hσ
    rwa [reverse_left] at hσ
  filter_upwards [Measure.ae_ae_of_ae_prod hn] with v hv
  have hi := hk.density_int.const_mul ‖v‖
  have hj := hk.first_int
  have hℓ := (hi.add'' hj).const_mul (ψ v)
  have hQ := hh.generator v
  refine (integral_mono_ae (row_int hf hg hR v) (hQ.add'' hℓ) ?_).trans ?_
  · filter_upwards [hv] with w hw
    refine hw.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_right (norm_sub_le v w)
      (show 0 ≤ product ψ ψ (v,w) from mul_nonneg (hh.nonneg _) (hh.nonneg _))).trans_eq ?_
    simp only [product]
    ring
  rw [integral_add hQ hℓ,integral_const_mul,integral_add hi hj,integral_const_mul,
    hk.mass,mul_one,mul_comm (ψ v)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl hk.first_bound)
    (hh.nonneg _))

theorem clip_band (hk : KineticBound ψ E) (hm : Measurable ψ)
    (ha : 0 < a) (hC : 0 < C) (hu : ψ ≤ᵐ[volume] bell C a) :
    ∃ f : Velocity → ℝ, HSE.Band f C a ∧ KineticBound f E ∧ f =ᵐ[volume] ψ := by
  let f := fun x => min (ψ x) (bell C a x)
  have he : f =ᵐ[volume] ψ := hu.mono fun x hx => min_eq_left hx
  have hn (x : Velocity) : 0 ≤ f x :=
    le_min (hk.nonneg _) (by unfold bell; positivity)
  have hv : (fun x => f x * ‖x‖^2) =ᵐ[volume] (fun x => ψ x * ‖x‖^2) :=
    he.mono fun _ hy => congrArg (· * _) hy
  refine ⟨f,⟨hm.min (by unfold bell; fun_prop),hn,fun _ => min_le_right _ _,ha⟩,
    ⟨hn,(integral_congr_ae he).trans hk.mass,hk.integrable.congr hv.symm,
      (integral_congr_ae hv).le.trans hk.energy⟩,he⟩

theorem gain_comparison (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R)
    (hk : KineticBound ψ E) (hm : Measurable ψ)
    (ha : 0 < a) (hC : 0 < C) (hu : ψ ≤ᵐ[volume] bell C a)
    (hf' : f ≤ᵐ[volume] ψ) (hg' : g ≤ᵐ[volume] ψ) :
    ∀ᵐ v : Velocity, gain f g v ≤ Q sphereRate ψ ψ v + (‖v‖ + √E) * ψ v := by
  obtain ⟨h,hh,hk',he⟩ := clip_band hk hm ha hC hu
  have hc := gain_comparison_band hf hg hR hh hk' (hf'.trans he.symm.le) (hg'.trans he.symm.le)
  filter_upwards [hc,he,Q_congr sphereRate he] with v hv hv' hq
  rwa [← hv',← hq]

end HSL
end FengWangKac.Boltzmann

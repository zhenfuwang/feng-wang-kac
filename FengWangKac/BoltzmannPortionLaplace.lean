import FengWangKac.BoltzmannTransformLimit

/-! # Joint Laplace bounds for normalized energy restrictions and bounded collision flows -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

namespace GaussianDatum

theorem portion_law (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hK : 0 < retained (lowEnergy K n) (tensorDensity f)) :
    SectorLaw (lowEnergy K n) (hf.portion K n) := by
  have he := hf.portion_ae K n
  exact ⟨(integral_congr_ae he).trans (conditioned_mass hK),conditioned_symmetric _ f he,
    (lowEnergy_sector _ n).conditioned_band hp h hK he⟩

theorem portion_laplace (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hl : LaplaceBound (hp.law : Measure Velocity) B)
    (hK : 0 < retained (lowEnergy K n) (tensorDensity f)) :
    JointLaplace (hf.portion K n) (retained (lowEnergy K n) (tensorDensity f))⁻¹ B := by
  let Z := retained (lowEnergy K n) (tensorDensity f)
  have hz : 0 < Z := hK
  have ht := tensor_laplace hp hl n
  obtain ⟨hi,hb⟩ := (transform_iff (tensorDensity_integrable hp.integrable)
    (ae_of_all _ (fun V => (tensorDensity_pos hp.pos V).le))).mp ht
  intro Ξ
  have hu := hb Ξ
  rw [one_mul] at hu
  have hm := (hf.portion_law hp h hK).laplace_integrable (lowEnergy_sector _ n) Ξ
  refine (integral_mono_ae hm ((hi Ξ).const_mul Z⁻¹) ?_).trans ?_
  · filter_upwards [hf.portion_ae K n] with V hv
    rw [hv,conditioned,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      (inv_pos.mpr hz).le
    by_cases hv' : V ∈ lowEnergy K n
    · exact (indicator_of_mem hv' _).le
    rw [indicator_of_notMem hv']
    exact (tensorDensity_pos hp.pos V).le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (inv_pos.mpr hz).le

theorem portion_transform (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hl : LaplaceBound (hp.law : Measure Velocity) B)
    (hW : IsMaxwell W g) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ht : 0 ≤ t)
    (hK : 0 < retained (lowEnergy K n) (tensorDensity f)) :
    JointTransform (ParticleFisher.law ((particleForm hn hw).flow t (hf.portion K n)))
      (retained (lowEnergy K n) (tensorDensity f))⁻¹ B := by
  have hs := lowEnergy_sector K n
  have hx := hf.portion_law hp h hK
  exact (hx.flow hs hn hw ht).transform hs
    (hx.propagate_laplace hs hW hn hw ht (hf.portion_laplace hp h hl hK))

theorem bounded_transform (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hl : LaplaceBound (hp.law : Measure Velocity) B)
    (hW : IsMaxwell W g) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ht : 0 ≤ t) :
    JointTransform (ParticleFisher.law (hf.boundedFlow hn hw t)) 1 B := by
  have hy := hf.bounded_law hn hw ht
  have hm := hf.retained_one hn
  have hu := hm.inv₀ one_ne_zero
  rw [inv_one] at hu
  refine transform_strong_limit (hf.portion_flow_limit hn hw t) hy.integrable
    (hy.bounds.mono fun _ hv => hv.1) ?_ hu
  filter_upwards [hm.eventually (lt_mem_nhds zero_lt_one)] with m hm'
  have hx := (hf.portion_law hp h hm').flow (lowEnergy_sector _ n) hn hw ht
  exact ⟨hx.integrable,hx.nonneg,hf.portion_transform hp h hl hW hn hw ht hm'⟩

end GaussianDatum

end FengWangKac.Boltzmann

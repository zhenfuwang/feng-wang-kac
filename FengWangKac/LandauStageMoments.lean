import FengWangKac.LandauStageFisher
import FengWangKac.LocalLandau

/-! # Differentiation against collision invariants in an open time window -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Run
variable (W : Run Z S)

private theorem moment_bound {f : Velocity → ℝ} {l L : ℝ} (hψ : LandauMoment ψ M)
    (hg : GaussianProfile l L f) :
    ∀ᵐ v ∂volume, ‖ψ v * f v‖ ≤ entropyEnvelope M L l v := by
  filter_upwards [hg.upper] with v hv
  rw [norm_mul, Real.norm_of_nonneg (hg.pos v).le]
  exact mul_le_mul (hψ.growth v) hv (hg.pos v).le (mul_nonneg hψ.nonneg (sq_nonneg _))

theorem moment_integrable (hψ : LandauMoment ψ M)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun v => ψ v * W.u t v) := by
  obtain ⟨l,hl,L,_,hp⟩ := W.profile
  exact (integrable_entropyEnvelope hl M L).mono'
    (hψ.diff.continuous.mul (W.flow.slice t ht)).aestronglyMeasurable
    (moment_bound hψ (hp t ht))

theorem moment_continuous (hψ : LandauMoment ψ M)
    : ContinuousOn (fun t => ∫ v, ψ v * W.u t v) (Icc 0 S) := by
  obtain ⟨l,hl,L,_,hp⟩ := W.profile
  refine continuousOn_of_dominated (F := fun t v => ψ v * W.u t v)
    (fun t ht => (W.moment_integrable hψ t ht.1).aestronglyMeasurable)
    (fun t ht => moment_bound hψ (hp t ht.1)) (integrable_entropyEnvelope hl M L) ?_
  filter_upwards with v
  exact continuousOn_const.mul ((W.time_continuous v).mono fun _ ht => ht.1)

theorem moment_derivative (hψ : LandauMoment ψ M)
    (ht : t ∈ Ioo 0 S) : HasDerivAt (fun s => ∫ v, ψ v * W.u s v) 0 t := by
  obtain ⟨l,hl,L,hL,G,H,he⟩ := W.bounds
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht.1 ht.2)
  have hb (s) (hs : s ∈ ball t δ) := he s (Ioo_subset_Icc_self (hball hs))
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self hδ)
  let F := fun s v => ψ v * W.u s v
  let F' := fun s v => ψ v * velocityDivergence (landauMassFlux (W.u s)) v
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [lt_mem_nhds ht.1] with s hs
    exact (W.moment_integrable hψ s hs.le).aestronglyMeasurable
  have henv := integrable_entropyEnvelope (hp.fluxWeight hl hL).pos M
    (3 * massFluxScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)))
  obtain ⟨hi,hzero⟩ := hψ.divergence_zero hf hl hL hp hd
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := t) hδ hmeas
    (W.moment_integrable hψ t ht.1.le) hi.aestronglyMeasurable
    (ae_of_all _ fun v s hs => hψ.rate_bound (hb s hs).2.1
      ((hb s hs).1.fluxWeight hl hL) (hb s hs).2.2 (hb s hs).1.pos v)
    henv (ae_of_all _ fun v s hs => (W.divergence (Ioo_subset_Ioc_self (hball hs)) v).const_mul (ψ v))
  have hz : (∫ v, F' t v) = 0 := hzero
  exact hz ▸ he.2

end Run

end Stage

end Landau

end FengWangKac

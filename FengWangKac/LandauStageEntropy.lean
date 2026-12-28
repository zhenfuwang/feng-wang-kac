import FengWangKac.LandauStageInvariants
import FengWangKac.PolynomialEntropyDissipation

/-! # Relative entropy identity and monotonicity before the stopping time -/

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

theorem entropy_integrable (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => W.u t v * log (W.u t v / maxwellian v)) := by
  obtain ⟨l,hl,L,hL,hp⟩ := W.profile
  have hg := hp t ht
  obtain ⟨B,hB,hb⟩ := equilibrium_entropy_majorant hl hL
  have hm := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  have hu := hg.integrable.aemeasurable
  refine hB.mono' (hu.mul (hu.div hm.aemeasurable).log).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using hb _ hg

theorem entropy_identity (ht : t ∈ Ioo 0 S) :
    Integrable (landauDissipationDensity (W.u t)) ∧
    HasDerivAt (fun s => velocityEntropy (W.u s) maxwellian)
      (-landauEntropyDissipation (W.u t)) t := by
  obtain ⟨l,hl,L,hL,G,H,he⟩ := W.bounds
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht.1 ht.2)
  have hb (s) (hs : s ∈ ball t δ) := he s (Ioo_subset_Icc_self (hball hs))
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self hδ)
  obtain ⟨id,ir,hr⟩ := hf.landau_entropy_ibp hp hl hL hd
  let F (s : ℝ) (v : Velocity) := W.u s v * log (W.u s v / maxwellian v)
  let F' (s : ℝ) := landauEntropyRate (W.u s)
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [lt_mem_nhds ht.1] with s hs
    exact (W.entropy_integrable s hs.le).aestronglyMeasurable
  have henv := integrable_entropyEnvelope (hp.fluxWeight hl hL).pos
    (landauEntropyVariableBound l L) (3 * massFluxScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)))
  have hd' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := t) hδ hmeas
    (W.entropy_integrable t ht.1.le) ir.aestronglyMeasurable
    (ae_of_all _ fun v s hs => (hb s hs).2.1.entropyRate_bound
      ((hb s hs).1.fluxWeight hl hL) (hb s hs).1 hl hL (hb s hs).2.2 v)
    henv (ae_of_all _ fun v s hs => (W.divergence (Ioo_subset_Ioc_self (hball hs))).entropy_derivative
      (hb s hs).1.pos v)
  refine ⟨id, ?_⟩
  rw [← hr]
  exact hd'.2

theorem entropy_antitone :
    AntitoneOn (fun t => velocityEntropy (W.u t) maxwellian) (Icc 0 S) := by
  obtain ⟨d,hd,L,hL,hp⟩ := W.profile
  have hc := continuousOn_velocityEntropy hd hL hp (ae_of_all _ W.time_continuous)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc.mono Icc_subset_Ici_self)
    (f' := fun t => -landauEntropyDissipation (W.u t)) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (W.entropy_identity ht).2.hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact neg_nonpos.mpr (landauEntropyDissipation_nonneg (W.flow.nonneg _ ht.1.le))

theorem entropy (ht : t ∈ Icc 0 S) :
    velocityEntropy (W.u t) maxwellian ≤ a.H₀ + log maxwellianScale + 3/2 :=
  (W.entropy_antitone (left_mem_Icc.mpr W.flow.horizon.le) ht ht.1).trans_eq
    W.density.velocityEntropy_maxwellian

end Run

end Stage

end Landau

end FengWangKac

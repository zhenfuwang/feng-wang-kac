import FengWangKac.KacCostSample
import FengWangKac.SharpSmoothTransportGaussian

/-! # Radial domination and integrable pair costs from a single Gaussian upper bound -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

variable {p : Velocity → ℝ} {L : ℝ}

/-- Lower bounds and second derivatives play no role in constructing the driving noises. -/
theorem gaussian_packet (hp : PositiveDensity p) (hL : 0 < L)
    (hg : ∀ v, p v ≤ L * exp (-‖v‖^2/L)) (N : ℕ) :
    ∃ W : RadialWeight N, Packet W (tensorDensity p) ∧ PairCost W := by
  let C := L ^ N * exp (L⁻¹ * N)
  have hC : 0 < C := by unfold C; positivity
  have hc := inv_pos.mpr hL
  let W : RadialWeight N := ⟨fun x => C * exp (-L⁻¹*x),by fun_prop,
    fun _ _ => by positivity,Integrable.of_integral_ne_zero (particle_gaussian_mass_pos hC hc).ne'⟩
  refine ⟨W,⟨tensorDensity_integrable hp.integrable,ae_of_all _ (fun V =>
    (tensorDensity_pos hp.pos V).le),ae_of_all _ fun V => ?_⟩,
    gaussian_pair_cost W hc (C := C) fun _ => rfl⟩
  refine le_trans ?_ (tensor_gaussian L L⁻¹ V).le
  refine Finset.prod_le_prod (fun _ _ => (hp.pos _).le)
    (fun i _ => (hg (V i)).trans_eq ?_)
  dsimp only
  rw [div_eq_mul_inv,neg_mul,neg_mul,mul_comm _ (L⁻¹)]

theorem gaussian_sample (hn : 0 < N) (hp : PositiveDensity p) (hL : 0 < L)
    (hg : ∀ v, p v ≤ L * exp (-‖v‖^2/L)) :
    ∃ (W : RadialWeight N) (Q : Measure (Answers (Configuration N)))
        (X : ℝ → Answers (Configuration N) → Configuration N),
      IsProbabilityMeasure Q ∧ Packet W (tensorDensity p) ∧ PairCost W ∧
      Sample W hn (law (tensorDensity p)) Q X := by
  obtain ⟨W,hw,hc⟩ := gaussian_packet hp hL hg N
  obtain ⟨Q,X,hQ,h,hp'⟩ := continuous_process hn hw.law_le
  obtain ⟨Y,hy,_⟩ := select_paths h hp'
  refine ⟨W,Q,Y,⟨?_⟩,hw,hc,hy⟩
  rw [hQ,hp.tensor_law,measure_univ]

end FengWangKac.KacProcess

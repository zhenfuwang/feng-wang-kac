import FengWangKac.KacProcessContinuous
import FengWangKac.KacWeakUniqueness
import FengWangKac.SharpSmoothProductLaw

/-! # Identifying the Markov flow from independent initial data -/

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

variable {p : Velocity → ℝ}

theorem product_packet (hp : InitialDensity a p) (N : ℕ) :
    ∃ W : RadialWeight N, Packet W (tensorDensity p) := by
  obtain ⟨C,hC,c,_,_,_,_,_,_,hb,_,hj⟩ := hp.integrable_radial_sandwich N
  let W : RadialWeight N := ⟨fun x => C * exp (-c * x),by fun_prop,
    fun x _ => mul_pos hC (exp_pos _),hj⟩
  refine ⟨W,tensorDensity_integrable (Integrable.of_integral_ne_zero
    (hp.mass.trans_ne one_ne_zero)),ae_of_all _ (fun V => (tensorDensity_pos hp.pos V).le),
    ae_of_all _ (fun V => (hb V).2)⟩

theorem Packet.flow_weak (hf : Packet W f) (hm : (∫ V, f V) = 1) :
    IsWeakKacSolution (flow W (law f)) ∧ flow W (law f) 0 =ᵐ[volume] f := by
  obtain ⟨hc,he⟩ := flow_spec hf.law_le
  have hi := he.trans hf.density_eq
  exact ⟨hc.weak ((integral_congr_ae hi).trans hm),hi⟩

theorem product_marginal (hn : 0 < N) (hp : InitialDensity a p)
    (hw : Packet W (tensorDensity p)) (hF : IsWeakKacSolution F)
    (hi : F 0 =ᵐ[volume] tensorDensity p) (ht : 0 ≤ t) :
    transport W t (law (tensorDensity p)) = law (F t) := by
  obtain ⟨hf,he⟩ := hw.flow_weak (tensorDensity_mass_one hp.mass)
  exact law_congr (hf.unique_product hn hp he hF (he.trans hi.symm) t ht)

end FengWangKac.KacProcess

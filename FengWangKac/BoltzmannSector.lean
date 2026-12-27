import FengWangKac.BoltzmannPositive
import FengWangKac.BoltzmannParticleDuality
import FengWangKac.BoltzmannBand
import FengWangKac.FluxRewriteScore

/-! # Bounded regions preserved by all collisions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}

/-- A measurable invariant region with every velocity in a fixed ball. -/
structure Sector (S : Set (Configuration n)) (R : ℝ) : Prop where
  measurable : MeasurableSet S
  finite : volume S ≠ ⊤
  bounded : ∀ V ∈ S, ∀ i, ‖V i‖ ≤ R
  invariant : ∀ V i j σ, collide i j V σ ∈ S ↔ V ∈ S

theorem lowEnergy_sector (K : ℝ) (n : ℕ) : Sector (lowEnergy K n) (√(K*n)) := by
  refine ⟨(lowEnergy_isCompact K n).measurableSet,(lowEnergy_isCompact K n).measure_ne_top,
    fun V hV i => ?_,fun V i j σ => ?_⟩
  · have he : ‖V‖^2 ≤ K*n := (norm_sq_le_energy V).trans hV
    exact (norm_le_pi_norm V i).trans ((Real.le_sqrt (norm_nonneg _)
      ((sq_nonneg _).trans he)).mpr he)
  simp only [lowEnergy,mem_setOf_eq,energy_eq_momentumEnergy,conserved]

namespace Sector

def constant (h : Sector S R) (a : ℝ) : State n :=
  (memLp_indicator_const 2 h.measurable a (μ := volume) (Or.inr h.finite)).toLp _

theorem constant_ae (h : Sector S R) (a : ℝ) :
    ⇑(h.constant a) =ᵐ[volume] S.indicator (fun _ => a) :=
  (memLp_indicator_const 2 h.measurable a (μ := volume) (Or.inr h.finite)).coeFn_toLp

theorem master_zero (h : Sector S R) (W : Rate) (a : ℝ) (V : Configuration n) :
    master W (S.indicator (fun _ => a)) V = 0 := by
  have he (i j : Fin n) (σ : Direction) :
      S.indicator (fun _ => a) (collide i j V σ) = S.indicator (fun _ => a) V := by
    by_cases hv : V ∈ S
    · rw [indicator_of_mem ((h.invariant V i j σ).mpr hv),indicator_of_mem hv]
    rw [indicator_of_notMem (mt (h.invariant V i j σ).mp hv),indicator_of_notMem hv]
  simp only [master,pairs,step,he,sub_self,mul_zero,integral_zero,ite_self,Finset.sum_const_zero]

theorem energy_zero (h : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (a : ℝ) :
    (particleForm hn hw).energy (h.constant a) = 0 := by
  let hm := memLp_indicator_const 2 h.measurable a (μ := volume) (Or.inr h.finite)
  rw [Form.energy,constant,particle_duality hn hw hm hm]
  simp only [h.master_zero,mul_zero,integral_zero,neg_zero]

theorem band_iff (h : Sector S R) (hd : 0 < d) (hm : d ≤ M) (x : State n) :
    Band volume S d M x ↔ x ∈ Icc (h.constant d) (h.constant M) := by
  rw [Set.mem_Icc,← Lp.coeFn_le,← Lp.coeFn_le]
  constructor
  · intro hx
    apply eventually_and.mp
    filter_upwards [h.constant_ae d,h.constant_ae M,hx.bounds] with V ha hb hc
    by_cases hs : V ∈ S
    · rw [ha,hb,indicator_of_mem hs,indicator_of_mem hs]
      exact hc.1 hs
    simp only [ha,hb,indicator_of_notMem hs,hc.2 hs,le_refl,and_self]
  rintro ⟨hl,hu⟩
  refine ⟨hd,hm,(Lp.memLp x).1,?_⟩
  filter_upwards [h.constant_ae d,h.constant_ae M,hl,hu] with V ha hb hc he
  rw [ha] at hc
  rw [hb] at he
  by_cases hs : V ∈ S
  · rw [indicator_of_mem hs] at hc he
    exact ⟨fun _ => ⟨hc,he⟩,fun hn => (hn hs).elim⟩
  rw [indicator_of_notMem hs] at hc he
  exact ⟨fun hn => (hs hn).elim,fun _ => he.antisymm hc⟩

theorem flow_band (h : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hx : Band volume S d M x) (ht : 0 ≤ t) :
    Band volume S d M ((particleForm hn hw).flow t x) := by
  have he := h.band_iff hx.floor hx.order
  obtain ⟨hl,hu⟩ := (he _).mp hx
  refine (he _).mpr ⟨?_,Form.barrier (particle_abs hn hw) ht (h.energy_zero hn hw M) hu⟩
  exact (Form.flow_fixed ht (h.energy_zero hn hw d)).symm.trans_le
    (Form.monotone_flow (particle_abs hn hw) ht hl)

end Sector
end FengWangKac.Boltzmann

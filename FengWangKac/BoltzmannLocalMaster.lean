import FengWangKac.BoltzmannLocalFrequency
import FengWangKac.BoltzmannCutoffWeak

/-! # Locality of the particle generator and of the weak equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal

def pairCap (K : ℝ) (n : ℕ) := 2 * (K*n)

theorem pair_on_sector {V : Configuration n} (hv : V ∈ lowEnergy K n) (i j : Fin n) :
    energy (extract i j V) ≤ pairCap K n := by
  have he : (n:ℝ) + totalKinetic V ≤ K*n := by
    rw [totalKinetic,← energy_eq_momentumEnergy]
    exact hv
  rw [pairCap]
  exact (pair_kinetic V i j).trans (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem Sector.local_master (hs : Sector S R)
    (he : ∀ V ∈ S, ∀ i j : Fin n, ∀ σ, W (extract i j V,σ) = W' (extract i j V,σ))
    (G : Configuration n → ℝ) :
    master W (S.indicator G) = S.indicator (master W' G) := by
  funext V
  by_cases hv : V ∈ S
  · rw [indicator_of_mem hv,master,master]
    congr 1
    apply pairs_agree
    intro i j _
    simp only [step,indicator_of_mem hv,indicator_of_mem ((hs.invariant V i j _).mpr hv),
      he V hv i j]
  have hh (i j : Fin n) (σ : Direction) : collide i j V σ ∉ S :=
    fun h => hv ((hs.invariant V i j σ).mp h)
  simp [master,step,pairs,hh,hv]

theorem master_restrict (W : Rate) (K : ℝ) (G : Configuration n → ℝ) :
    master W ((lowEnergy K n).indicator G) = (lowEnergy K n).indicator (master W G) :=
  (lowEnergy_sector K n).local_master (fun _ _ _ _ _ => rfl) G

theorem master_stable (W : Rate) (h : pairCap K n ≤ D) (G : Configuration n → ℝ) :
    master (W.below D) ((lowEnergy K n).indicator G) =
      (lowEnergy K n).indicator (master W G) := by
  refine (lowEnergy_sector K n).local_master ?_ G
  intro V hv i j σ
  rw [Rate.below_eq]
  exact if_pos ((pair_on_sector hv i j).trans h)

theorem restrict_pairing (K : ℝ) (x y : State n) :
    ⟪restrictEnergy K x,y⟫_ℝ = ∫ V, (lowEnergy K n).indicator y V * x V := by
  rw [pairing]
  apply integral_congr_ae
  filter_upwards [restrictEnergy_ae K x] with V hv
  rw [hv]
  by_cases h : V ∈ lowEnergy K n <;> simp [h,mul_comm]

theorem restrict_norm (K : ℝ) (x : State n) : ‖restrictEnergy K x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrictEnergy_ae K x] with V hv
  by_cases h : V ∈ lowEnergy K n <;> simp [hv,h]

theorem LocalFrequency.restrict_op (h : LocalFrequency W B) (hn : 2 ≤ n)
    (K : ℝ) (x y : State n) :
    ⟪-((h.form hn (pairCap K n)).op (restrictEnergy K x)),y⟫_ℝ =
      ∫ V, x V * master W ((lowEnergy K n).indicator y) V := by
  have he := particle_test hn (h (pairCap K n)) (restrictEnergy K x) (Lp.memLp y)
  rw [Lp.toLp_coeFn] at he
  rw [inner_neg_left,form,he,neg_neg,master_restrict]
  apply integral_congr_ae
  filter_upwards [restrictEnergy_ae K x] with V hv
  rw [hv]
  by_cases hV : V ∈ lowEnergy K n
  · rw [indicator_of_mem hV,indicator_of_mem hV]
    exact congrArg (x V * ·) (by
      have ht := master_stable W (le_refl (pairCap K n)) (⇑y)
      rw [master_restrict] at ht
      simpa only [indicator_of_mem hV] using congrFun ht V)
  simp [hV]

end FengWangKac.Boltzmann

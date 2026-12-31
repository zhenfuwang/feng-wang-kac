import FengWangKac.BoltzmannHSLwjDual

/-! # Compact tests extend to Hilbert closures and localize by exchangeability -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

open KacFisherPropagation

variable {Y : Configuration n → Velocity} {Z : Fin n → Configuration n → Velocity}

theorem observable_continuous (hf : Continuous F) (hc : HasCompactSupport F) :
    Continuous (fun x : State n => ∫ V, F V * x V) := by
  have hm : MemLp F 2 volume := hf.memLp_of_hasCompactSupport hc
  suffices (fun x : State n => ∫ V, F V * x V) =
      (fun x : State n => ⟪hm.toLp F,x⟫_ℝ) by
    rw [this]
    exact continuous_const.inner continuous_id
  funext x
  rw [pairing]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with V hV
  rw [hV]

theorem dual_continuous (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (a c : ℝ) (i : Fin n) : Continuous (fun x : State n => dual a c Y i x) :=
  (continuous_const.mul (observable_continuous (continuous_particleDivergence hy i)
    (compact_div_one hk i))).sub (continuous_const.mul
      ((observable_continuous (hy.continuous.norm.pow 2) (compact_sq_norm hk)).add
        continuous_const))

theorem dual_ae (h : F =ᵐ[volume] G) (a c : ℝ) (Y : Configuration n → Velocity)
    (i : Fin n) : dual a c Y i F = dual a c Y i G := by
  unfold dual
  have hm (H : Configuration n → ℝ) :
      (∫ V, H V * F V) = ∫ V, H V * G V := by
    apply integral_congr_ae
    filter_upwards [h] with V hV
    rw [hV]
  rw [hm (particleDivergence Y i),hm (fun V => ‖Y V‖^2)]

theorem dual_sublevel (hx : x ∈ sublevel n a K)
    (hz : ∀ i, ContDiff ℝ 1 (Z i)) (hk : ∀ i, HasCompactSupport (Z i))
    (ha : 0 < a) (c : ℝ) : (∑ i, dual a c (Z i) i x) ≤ K := by
  refine closure_minimal (t := {x : State n | (∑ i, dual a c (Z i) i x) ≤ K}) ?_
    (isClosed_le (continuous_finset_sum _ fun i _ => dual_continuous (hz i) (hk i) a c i)
      continuous_const) hx
  rintro _ ⟨F,hf,rfl,hi⟩
  change (∑ i, dual a c (Z i) i hf.state) ≤ K
  simp_rw [dual_ae hf.ae]
  exact (dual_sum hf hz hk ha c).trans hi.le

theorem dual_relabel (he : ExchangeableDensity F) (ρ : Equiv.Perm (Fin n))
    (a c : ℝ) (Y : Configuration n → Velocity) (i : Fin n) :
    dual a c (Y ∘ relabel ρ) (ρ i) F = dual a c Y i F := by
  have h : F ∘ relabel ρ =ᵐ[volume] F := he ρ
  rw [← dual_ae h]
  simp only [dual,particleDivergence_relabel,Function.comp_apply]
  have hu (H : Configuration n → ℝ) := (relabel_measurePreserving ρ).integral_comp' H
  rw [hu (fun V => particleDivergence Y i V * F V),hu (fun V => ‖Y V‖^2 * F V),
    hu (fun V => ‖Y V‖^2)]

theorem dual_coordinate (hx : x ∈ sublevel n a K) (he : ExchangeableDensity x)
    (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) (ha : 0 < a)
    (c : ℝ) (i : Fin n) : n*dual a c Y i x ≤ K := by
  let Z (j : Fin n) := Y ∘ relabel (Equiv.swap i j)
  have hz (j) : ContDiff ℝ 1 (Z j) := hy.comp ((relabel_contDiff _).of_le (by simp))
  have hu (j) : HasCompactSupport (Z j) := by
    have h : IsCompact (tsupport Y) := hk
    let ρ := Equiv.swap i j
    refine HasCompactSupport.of_support_subset_isCompact
      (h.image (relabel_contDiff ρ.symm).continuous) ?_
    intro V hV
    exact ⟨relabel ρ V,subset_tsupport Y hV,relabel_symm ρ V⟩
  have h (j) : dual a c (Z j) j x = dual a c Y i x := by
    simpa only [Z,Equiv.swap_apply_left] using dual_relabel he (Equiv.swap i j) a c Y i
  simpa only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    dual_sublevel hx hz hu ha c

end ParticleFI
end FengWangKac.Boltzmann

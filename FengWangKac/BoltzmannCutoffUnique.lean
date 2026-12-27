import FengWangKac.BoltzmannWeakLinear

/-! # Uniqueness of Gaussian-bounded solutions of the finite-frequency master equation -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology
open scoped InnerProductSpace
variable {X Y : ℝ → Configuration n → ℝ} {C' a' : ℝ}

namespace CutoffSolution

theorem square (h : CutoffSolution W f C a X) (ha : 0 < a) (ht : 0 ≤ t) : MemLp (X t) 2 := by
  apply (profile_L2 C ha).mono' (h.law t ht).integrable.1
  filter_upwards [(h.law t ht).bounds] with V hv using
    (Real.norm_of_nonneg hv.1).trans_le hv.2

def state (h : CutoffSolution W f C a X) (ha : 0 < a) (t : ℝ) : State n :=
  if ht : 0 ≤ t then (h.square ha ht).toLp _ else 0

theorem state_ae (h : CutoffSolution W f C a X) (ha : 0 < a) (ht : 0 ≤ t) :
    ⇑(h.state ha t) =ᵐ[volume] X t := by
  rw [state,dif_pos ht]
  exact (h.square ha ht).coeFn_toLp

theorem state_bound (h : CutoffSolution W f C a X) (ha : 0 < a) (ht : 0 ≤ t) :
    ‖h.state ha t‖ ≤ ‖upper n C ha‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.state_ae ha ht,upper_ae n C ha,(h.law t ht).bounds] with V hv hw hi
  rw [hv,hw,Real.norm_of_nonneg hi.1,Real.norm_of_nonneg (hi.1.trans hi.2)]
  exact hi.2

theorem weak (h : CutoffSolution W f C a X) (ha : 0 < a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) : WeakLinear (-(particleForm hn hw).op) (h.state ha) := by
  intro y t ht
  have he (r : ℝ) (hr : 0 ≤ r) : ⟪h.state ha r,y⟫_ℝ = ∫ V, y V * X r V := by
    rw [pairing]
    apply integral_congr_ae
    filter_upwards [h.state_ae ha hr] with V hv
    rw [hv,mul_comm]
  have hi := particle_test hn hw (h.state ha t) (Lp.memLp y)
  rw [Lp.toLp_coeFn] at hi
  rw [ContinuousLinearMap.neg_apply,inner_neg_left,hi,neg_neg]
  have hm : (∫ V, h.state ha t V * master W y V) = ∫ V, X t V * master W y V := by
    apply integral_congr_ae
    filter_upwards [h.state_ae ha ht] with V hv using congrArg (· * master W y V) hv
  rw [hm]
  exact (h.derivative _ (Lp.memLp y) t ht).hasDerivWithinAt.congr he (he t ht)

theorem unique (h : CutoffSolution W f C a X) (h' : CutoffSolution W f C' a' Y)
    (ha : 0 < a) (ha' : 0 < a') (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (ht : 0 ≤ t) : X t =ᵐ[volume] Y t := by
  let Z := fun r => h.state ha r - h'.state ha' r
  have hz : Z 0 = 0 := sub_eq_zero.mpr (Lp.ext
    (((h.state_ae ha le_rfl).trans h.initial).trans
      ((h'.state_ae ha' le_rfl).trans h'.initial).symm))
  have hb (r : ℝ) (hr : 0 ≤ r) :
      ‖Z r‖ ≤ ‖upper n C ha‖ + ‖upper n C' ha'‖ :=
    (norm_sub_le _ _).trans (add_le_add (h.state_bound ha hr) (h'.state_bound ha' hr))
  have hd : WeakLinear (-(particleForm hn hw).op) Z := by
    intro y r hr
    simp only [Z,map_sub,inner_sub_left]
    exact (h.weak ha hn hw y r hr).sub (h'.weak ha' hn hw y r hr)
  have he : h.state ha t = h'.state ha' t := sub_eq_zero.mp (hd.zero hb hz ht)
  exact (h.state_ae ha ht).symm.trans (he ▸ h'.state_ae ha' ht)

end CutoffSolution
end FengWangKac.Boltzmann

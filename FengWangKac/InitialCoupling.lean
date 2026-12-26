import FengWangKac.InitialCouplingTaylor

/-!
# Coupling the diffusion at two opposite displacements

The perturbed columns match the first variation of the convolution
coefficient at the central velocity. Only ellipticity at the central
velocity and global entry derivative bounds enter the construction.
In particular the original frame can be discontinuous.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac
open Higher Bernstein

namespace InitialCoupling

variable {A B G c R : ℝ} {f : Velocity → ℝ} {S : Velocity → DiffusionFrame}

theorem local_lower (hb : HigherBounds A B G c f S) {x : Velocity} (hx : ‖x‖ ≤ R)
    (p : Velocity) : c / (R + 1)^3 * ‖p‖^2 ≤ frameQuadratic (S x) p := by
  have hd : bracket x ≤ R + 1 := by
    have h := bracket_le_dist_add x 0
    rw [sub_zero,show bracket 0 = 1 by simp [bracket]] at h
    exact h.trans (add_le_add hx le_rfl)
  have hpos := bracket_pos x
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hb.c_pos.le (by positivity) (pow_le_pow_left₀ hpos.le hd 3))
    (sq_nonneg _)).trans (hb.lower x p)

theorem estimate (hb : HigherBounds A B G c f S) (hR : 0 < R) (x h : Velocity)
    (hx : ‖x‖ ≤ R) :
    let K := 9 * (3*A/2)^2 / (c / (R+1)^3)
    ∃ b : DiffusionFrame, frameTrace b ≤ K * ‖h‖^2 ∧
      ∀ e : ℝ, |e| = 1 → ∀ H : Velocity →L[ℝ] Velocity,
        |frameHessian (S (x + e • h)) H - frameHessian (fun i => S x i + e • b i) H| ≤
          9 * (9 * A + K) * ‖H‖ * ‖h‖^2 := by
  intro K
  let M := fun i j => D h (entries S i j) x
  have hm (i j) : M i j = M j i := by
    have he : entries S i j = entries S j i := funext fun y => frameBilinear_comm _ _ _
    unfold M
    rw [he]
  have h₁ (i j) : |M i j| ≤ 3 * A * ‖h‖ := (initial_entries hb x h i j).1
  have hc := hb.c_pos
  obtain ⟨b,hb',he⟩ := lift_symmetric (by positivity) (local_lower hb hx) M hm h₁
  have ht : frameTrace b ≤ K * ‖h‖^2 := hb'.trans_eq (by unfold K; ring)
  refine ⟨b,ht,fun e hε H => ?_⟩
  have h₂ (i j) :
      |entry (S (x + e • h)) i j - entry (fun k => S x k + e • b k) i j| ≤
        (9 * A + K) * ‖h‖^2 := by
    have hs : e^2 = 1 := by rw [← sq_abs,hε,one_pow]
    have hv := (initial_entries hb x (e • h) i j).2
    rw [norm_smul,Real.norm_eq_abs,hε,one_mul,D,map_smul,smul_eq_mul] at hv
    change |entry (S (x + e • h)) i j - entry (S x) i j - e * M i j| ≤ _ at hv
    rw [he,hs,one_mul,← sub_sub,← sub_sub,add_mul]
    exact (abs_sub _ _).trans (add_le_add hv ((entry_trace b i j).trans ht))
  exact (hessian_difference h₂ H).trans_eq (by ring)

end InitialCoupling

/-- A uniform coupling for the local second-difference argument at the
initial time. Both signs use the same perturbation of the center frame. -/
theorem initial_coupling {l L G R : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 < G)
    (hR : 0 < R) :
    ∃ B > (0 : ℝ), ∀ {f : Velocity → ℝ} {S : Velocity → DiffusionFrame},
      ContDiff ℝ ∞ f → GaussianProfile l L f →
      (∀ v, ‖logGradient f v‖ ≤ G * bracket v) →
      (∀ v p, frameQuadratic (S v) p = landauQuadratic f v p) →
      ∀ x h : Velocity, ‖x‖ ≤ R → ‖h‖ ≤ 1 →
        ∃ b : DiffusionFrame, frameTrace b ≤ B * ‖h‖ ^ 2 ∧
          ∀ e : ℝ, |e| = 1 → ∀ H : Velocity →L[ℝ] Velocity,
            |frameHessian (S (x + e • h)) H - frameHessian (fun i => S x i + e • b i) H| ≤
              B * ‖H‖ * ‖h‖ ^ 2 := by
  obtain ⟨A,hA,T,_,c,hc,hb⟩ := higher_bounds_of_gaussian hl hL hG.le
  let K := 9 * (3*A/2)^2 / (c / (R+1)^3)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨9 * (9*A + K),by positivity,?_⟩
  intro f S hf hp hg hS x h hx _
  have ha := hb f S (hf.differentiable (by simp)) hp hg hS
  obtain ⟨b,ht,he⟩ := InitialCoupling.estimate ha hR x h hx
  refine ⟨b,ht.trans ?_,he⟩
  exact mul_le_mul_of_nonneg_right (show K ≤ 9 * (9*A + K) by linarith only [hk,hA])
    (sq_nonneg _)

end FengWangKac

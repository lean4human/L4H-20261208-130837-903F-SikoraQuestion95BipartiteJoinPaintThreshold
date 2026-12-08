-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Combinatorics.Graph.Coloring.PaintThreshold

open D5.S3.Combinatorics.Graph.Coloring.PaintGame

private theorem sikora_paint_winning_iff {r : ℕ} {sizes : Fin r → ℕ}
    (p : SikoraPaintPosition sizes) :
    sikoraPaintWinning p ↔ Winning (⟨p.remaining, p.tokens⟩ : Position sizes) := by
  have winning_step (q : SikoraPaintPosition sizes) :
      sikoraPaintWinning q ↔ sikoraPaintSafe q ∧
        ∀ marked, sikoraPaintMark q marked →
          ∃ painted, sikoraPaintReply marked painted ∧
            sikoraPaintWinning (sikoraPaintNext q marked painted) := by
    conv_lhs => rw [sikoraPaintWinning, WellFounded.fix_eq]
    split <;> simp_all [Subtype.exists, sikoraPaintWinning]
  have reply_iff (marked painted : Finset (Vertex sizes)) :
      sikoraPaintReply marked painted ↔ LegalReply marked painted := by
    change (painted ⊆ marked ∧ ∀ v ∈ painted, ∀ w ∈ painted, ¬ v.1 ≠ w.1) ↔
      (painted ⊆ marked ∧ ∀ v ∈ painted, ∀ w ∈ painted, v.1 = w.1)
    simp
  induction p using sikoraPaintRound_wellFounded.induction with
  | h p ih =>
    rw [winning_step, winning_iff]
    change (sikoraPaintSafe p ∧ _) ↔ (sikoraPaintSafe p ∧ _)
    refine and_congr_right fun safe => ?_
    apply forall_congr'
    intro marked
    apply imp_congr_right
    intro legalMark
    apply exists_congr
    intro painted
    rw [← reply_iff]
    refine and_congr_right fun reply => ?_
    exact ih _ ⟨safe, marked, painted, legalMark, reply, rfl⟩

private theorem sikora_paint_number_eq (m k : ℕ) :
    sikoraPaintNumber m k = paintNumber (sikoraParts m k) := by
  have budget_iff (n : ℕ) :
      (n ∈ {n | sikoraPaintWinning (⟨Finset.univ, fun _ => n⟩ :
        SikoraPaintPosition (sikoraPaintParts m k))}) ↔
          paintNumber (sikoraParts m k) ≤ n := by
    exact (sikora_paint_winning_iff _).trans paintable_iff_paintNumber_le
  have wins := (budget_iff (paintNumber (sikoraParts m k))).mpr le_rfl
  refine le_antisymm (Nat.sInf_le wins) ?_
  exact (budget_iff _).mp (Nat.sInf_mem ⟨_, wins⟩)

/-- The two finite bounds in the upstream theorem for the portal's game. -/
theorem sikora_paint_threshold_bounds (m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, IsLeast {j : ℕ | sikoraPaintNumber m j = j + 2} k ∧
      m - 2 ≤ k ∧ k ≤ 42 * m := by
  simpa only [sikora_paint_number_eq, IsSikoraThreshold] using sikora_question_9_5 m hm

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨2, 42, 4, by decide, by decide, by decide, ?_⟩
  intro m hm
  obtain ⟨k, least, lower, upper⟩ := sikora_paint_threshold_bounds m hm
  exact ⟨k, least, fun large => ⟨by omega, upper⟩⟩

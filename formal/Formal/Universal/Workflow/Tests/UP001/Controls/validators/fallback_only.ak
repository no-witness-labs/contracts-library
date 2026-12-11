use cardano/script_context.{Proposing, ScriptContext}

validator fallback_only {
  else(ctx: ScriptContext) {
    when ctx.info is {
      Proposing { .. } -> True
      _ -> False
    }
  }
}

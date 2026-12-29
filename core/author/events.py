from author.execution import Execution


class Events(Execution):
    statement = "event-rules"
    goal = "events"
    scope = "events"
    progress = "requires-return"
    history = "unused-model-fields-omitted"

    def selected(self, source, name):
        report = super().selected(source, name)
        report["system"] = dict(
            replies="all-permitted", progress=self.progress,
            history=self.history,
        )
        return report


class Prefixes(Events):
    statement = "prefix-rules"
    goal = "prefix-events"
    scope = "event-prefixes"
    progress = "next-request-or-return"
    history = "physical-calls-without-private-history-clauses"
